#![allow(clippy::question_mark, reason = "Aeneas cannot yet model the Try trait used by ?")]

use crate::Error;
use crate::hash::{CHAIN, ENCODING, FORS_ROOTS, FORS_TREE, Hash, Position, TREE, WOTS_PK, adrs, th};
use crate::keccak::keccak256;
use crate::params::{
    A, FORS_LEN, FRAME, K, LAYERS, MESSAGE_LEN, N, OPENING_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, T, V, W, WOTS_LEN,
};

// All callers split fixed-size inputs at the field boundaries in params.rs.
fn read<const L: usize>(bytes: &[u8]) -> [u8; L] {
    let mut out = [0; L];
    out.copy_from_slice(bytes);
    out
}

pub fn chain(at: Position, i: usize, mut value: Hash, mut start: usize, stop: usize) -> Hash {
    while start < stop {
        value = at.th(CHAIN, i, start, &value);
        start += 1;
    }
    value
}

pub fn digits_from_hash(h: &Hash) -> Option<[usize; V]> {
    let mut x = [0; V];
    let mut sum = 0;
    let mut i = 0;
    while i < V {
        let digit = usize::from((h[i / 2] >> (4 - 4 * (i % 2))) & 15);
        x[i] = digit;
        sum += digit;
        i += 1;
    }
    if sum == T { Some(x) } else { None }
}

fn digits(at: Position, m: &Hash, counter: &[u8]) -> Option<[usize; V]> {
    let h: Hash = keccak256(&[at.p, &at.adrs(ENCODING, 0, 0), m, counter]);
    digits_from_hash(&h)
}

fn wots_pk_from_sig(at: Position, m: &Hash, sig: &[u8]) -> Option<Hash> {
    let (counter, values) = sig.split_at(4);
    let Some(x) = digits(at, m, counter) else { return None };
    let mut ends = [0; V * N];
    let mut i = 0;
    while i < V {
        let from = i * N;
        let end = chain(at, i, read(&values[from..from + N]), x[i], W - 1);
        ends[from..from + N].copy_from_slice(&end);
        i += 1;
    }
    Some(at.th(WOTS_PK, 0, 0, &ends))
}

pub fn tree_node(p: &Hash, layer: usize, tree: usize) -> impl Fn(usize, usize, &[u8]) -> Hash {
    move |z, i, x| th(p, &adrs(layer, tree, TREE, 0, z, i), x)
}

fn climb(node: impl Fn(usize, usize, &[u8]) -> Hash, mut value: Hash, index: usize, path: &[u8]) -> Hash {
    let mut z = 0;
    while z < path.len() / N {
        let sibling = &path[z * N..z * N + N];
        let mut children = [0; 2 * N];
        if (index >> z) & 1 == 0 {
            children[..N].copy_from_slice(&value);
            children[N..].copy_from_slice(sibling);
        } else {
            children[..N].copy_from_slice(sibling);
            children[N..].copy_from_slice(&value);
        }
        z += 1;
        value = node(z, index >> z, &children);
    }
    value
}

fn fors_node(at: Position, c: usize) -> impl Fn(usize, usize, &[u8]) -> Hash {
    move |z, i, x| at.th(FORS_TREE, z, (c << (A - z)) + i, x)
}

fn fors_pk_from_sig(at: Position, indices: &[usize; K], sig: &[u8]) -> Hash {
    let mut roots = [0; K * N];
    let mut c = 0;
    while c < K {
        let node = fors_node(at, c);
        let s = indices[c];
        let from = c * OPENING_LEN;
        let (secret, path) = sig[from..from + OPENING_LEN].split_at(N);
        let leaf = node(0, s, secret);
        let root = climb(node, leaf, s, path);
        roots[c * N..c * N + N].copy_from_slice(&root);
        c += 1;
    }
    at.th(FORS_ROOTS, 0, 0, &roots)
}

fn bits(d: &[u8; 24], from: usize, count: usize) -> usize {
    let mut n = 0;
    let mut i = from;
    while i < from + count {
        n = (n << 1) | usize::from((d[i / 8] >> (7 - i % 8)) & 1);
        i += 1;
    }
    n
}

// FIPS 205 byte-aligned layout: bytes 0..20 FORS indices, 20..23 low 23 bits (tree), 23 low 5 bits (leaf).
pub fn digest(r: &Hash, p: &Hash, root: &Hash, m: &[u8; MESSAGE_LEN]) -> (usize, [usize; K]) {
    parse_digest(&keccak256(&[r, p, root, FRAME, m]))
}

fn parse_digest(d: &[u8; 24]) -> (usize, [usize; K]) {
    let mut indices = [0; K];
    let mut c = 0;
    while c < K {
        indices[c] = bits(d, A * c, A);
        c += 1;
    }
    ((bits(d, 161, 23) << 5) | bits(d, 187, 5), indices)
}

pub const fn position(p: &Hash, index: usize, layer: usize) -> Position<'_> {
    const OFFSETS: [usize; 3] = [0, LAYERS[0], LAYERS[0] + LAYERS[1]];
    let e = index >> OFFSETS[layer];
    Position {
        p,
        layer,
        tree: e >> LAYERS[layer],
        leaf: e % (1 << LAYERS[layer]),
    }
}

/// A leanSPHINCS public key (`P || root`, 36 bytes).
///
/// ```
/// # use leansphincs::{VerifyingKey, MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN};
/// let key = VerifyingKey::from_bytes(&[0; PUBLIC_KEY_LEN]);
/// assert!(key.verify(&[0; MESSAGE_LEN], &[0; SIGNATURE_LEN]).is_err());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifyingKey {
    pub(crate) p: Hash,
    pub(crate) root: Hash,
}

impl VerifyingKey {
    /// Decodes a verifying key from its 36-byte representation.
    #[must_use]
    pub fn from_bytes(bytes: &[u8; PUBLIC_KEY_LEN]) -> Self {
        let (p, root) = bytes.split_at(N);
        Self {
            p: read(p),
            root: read(root),
        }
    }

    /// Encodes this verifying key into its 36-byte representation.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        core::array::from_fn(|i| if i < N { self.p[i] } else { self.root[i - N] })
    }

    /// Verifies that `signature` is a valid signature of `message` under this key.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidSignature`] if verification fails.
    pub fn verify(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Result<(), Error> {
        match self.root_from_sig(message, signature) {
            Some(root) if root == self.root => Ok(()),
            _ => Err(Error::InvalidSignature),
        }
    }

    fn root_from_sig(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Option<Hash> {
        let (r, rest) = signature.split_at(N);
        let (fors, rest) = rest.split_at(FORS_LEN);
        let (index, indices) = digest(&read(r), &self.p, &self.root, message);
        let m = fors_pk_from_sig(position(&self.p, index, 0), &indices, fors);
        let (s0, rest) = rest.split_at(WOTS_LEN + LAYERS[0] * N);
        let (s1, s2) = rest.split_at(WOTS_LEN + LAYERS[1] * N);
        let Some(m) = verify_layer(&self.p, index, 0, &m, s0) else {
            return None;
        };
        let Some(m) = verify_layer(&self.p, index, 1, &m, s1) else {
            return None;
        };
        verify_layer(&self.p, index, 2, &m, s2)
    }
}

fn verify_layer(p: &Hash, index: usize, layer: usize, m: &Hash, sig: &[u8]) -> Option<Hash> {
    let at = position(p, index, layer);
    let (wots, path) = sig.split_at(WOTS_LEN);
    let Some(pk) = wots_pk_from_sig(at, m, wots) else {
        return None;
    };
    Some(climb(tree_node(p, layer, at.tree), pk, at.leaf, path))
}
