"""Shared routines (Python 3 standard library only).

Graphs are dicts  vertex -> set of neighbours.  All statements about membership in the
class I are certified *from the definition*: a graph is accepted when it can be reduced to
K(1) by deletions (I1) of vertices whose neighbourhoods are, recursively, accepted.  Such a
reduction is a sequence of contractible transformations, hence a proof of membership in I.
(The certificate is sufficient, not necessary; it is only used to confirm membership.)
"""
from itertools import combinations

# ------------------------------------------------------------------ graphs
def graph(vertices, edges):
    adj = {u: set() for u in vertices}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    return adj

def induced(adj, S):
    S = set(S)
    return {u: adj[u] & S for u in S}

def connected(adj, S=None):
    S = set(adj) if S is None else set(S)
    if not S: return False
    seen, stack = set(), [next(iter(S))]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u); stack.extend((adj[u] & S) - seen)
    return seen == S

def is_cone(adj, S):
    return any(S - {u} <= adj[u] for u in S)

# ------------------------------------------------------------------ certificate of membership in I
def in_I(adj, S):
    """True if the subgraph induced on S reduces to a point by I1-deletions with certified links."""
    memo = {}
    def rec(S):
        if S in memo: return memo[S]
        if not S: return False
        if len(S) == 1 or is_cone(adj, S): memo[S] = True; return True
        if not connected(adj, S): memo[S] = False; return False
        # greedy pass first (fast), then full backtracking if needed
        T = set(S)
        while len(T) > 1 and not is_cone(adj, T):
            for u in sorted(T):
                if rec(frozenset(adj[u] & T)):
                    T.discard(u); break
            else: break
        if len(T) == 1 or is_cone(adj, T): memo[S] = True; return True
        r = any(rec(frozenset(adj[u] & S)) and rec(S - {u}) for u in sorted(S))
        memo[S] = r; return r
    return rec(frozenset(S))

# ------------------------------------------------------------------ moves
def apply_move(adj, m, check=True):
    """m = ['I1',u] | ['I2',z,S] | ['I3',a,b,...] | ['I4',a,b,...].  Returns False if illegal."""
    k = m[0]
    if k == 'I1':
        u = m[1]
        if check and not in_I(adj, adj[u]): return False
        for x in adj[u]: adj[x].discard(u)
        del adj[u]
    elif k in ('I3', 'I4'):
        a, b = m[1], m[2]
        if (b in adj[a]) != (k == 'I3'): return False
        if check and not in_I(adj, adj[a] & adj[b]): return False
        if k == 'I3': adj[a].discard(b); adj[b].discard(a)
        else: adj[a].add(b); adj[b].add(a)
    elif k == 'I2':
        z, S = m[1], set(m[2])
        if z in adj or not S <= set(adj): return False
        if check and not in_I(adj, S): return False
        adj[z] = set(S)
        for x in S: adj[x].add(z)
    else:
        return False
    return True

# ------------------------------------------------------------------ clique complex and homology
def cliques(adj, S=None):
    S = set(adj) if S is None else set(S)
    V = sorted(S); out = {1: [(u,) for u in V]}; k = 1
    while out[k]:
        nxt = []
        for c in out[k]:
            common = set.intersection(*(adj[u] & S for u in c))
            nxt.extend(c + (w,) for w in sorted(common) if w > c[-1])
        k += 1; out[k] = nxt
    del out[k]
    return out

def f_vector(adj, S=None):
    return tuple(len(v) for k, v in sorted(cliques(adj, S).items()))

def _diag(M):
    """nonzero diagonal of a diagonal form of the integer matrix M (rank and torsion)"""
    A = [r[:] for r in M]; m = len(A); n = len(A[0]) if m else 0; d = []; r = 0
    while r < min(m, n):
        best = None
        for i in range(r, m):
            for j in range(r, n):
                x = A[i][j]
                if x and (best is None or abs(x) < best[0]): best = (abs(x), i, j)
            if best and best[0] == 1: break
        if best is None: break
        _, i, j = best
        A[r], A[i] = A[i], A[r]
        for row in A: row[r], row[j] = row[j], row[r]
        while True:
            p = A[r][r]; clean = True
            for i in range(r + 1, m):
                if A[i][r]:
                    q = A[i][r] // p
                    for j in range(r, n): A[i][j] -= q * A[r][j]
                    if A[i][r]: A[r], A[i] = A[i], A[r]; clean = False; break
            if not clean: continue
            for j in range(r + 1, n):
                if A[r][j]:
                    q = A[r][j] // p
                    for i in range(r, m): A[i][j] -= q * A[i][r]
                    if A[r][j]:
                        for row in A: row[r], row[j] = row[j], row[r]
                        clean = False; break
            if clean: break
        d.append(abs(A[r][r])); r += 1
    return d

def _rank_mod_p(cols, p):
    piv = {}; rank = 0
    for col in cols:
        x = {i: v % p for i, v in col.items() if v % p}
        while x:
            h = max(x)
            if h in piv:
                f = x[h]
                for i, v in piv[h].items():
                    nv = (x.get(i, 0) - f * v) % p
                    if nv: x[i] = nv
                    else: x.pop(i, None)
            else:
                inv = pow(x[h], p - 2, p); piv[h] = {i: v * inv % p for i, v in x.items()}; rank += 1; break
    return rank

def _boundaries(adj, S):
    cl = cliques(adj, S); K = max(cl)
    idx = {k: {c: i for i, c in enumerate(cl[k])} for k in cl}
    B = {}
    for k in range(2, K + 1):
        B[k] = [{idx[k - 1][c[:j] + c[j + 1:]]: (-1) ** j for j in range(k)} for c in cl[k]]
    return cl, B

def reduced_homology_Z(adj, S=None):
    """list of (free rank, torsion coefficients) of the reduced integral homology of Delta"""
    cl, B = _boundaries(adj, S); K = max(cl); D = {}
    for k in range(2, K + 1):
        M = [[0] * len(cl[k]) for _ in cl[k - 1]]
        for col, bd in enumerate(B[k]):
            for i, v in bd.items(): M[i][col] = v
        D[k] = _diag(M)
    res = []
    for k in range(1, K + 1):
        out_rank = len(D[k]) if k >= 2 else 1
        inc = D.get(k + 1, [])
        res.append((len(cl[k]) - out_rank - len(inc), sorted(x for x in inc if x > 1)))
    return res

def reduced_betti_mod_p(adj, S=None, p=2):
    cl, B = _boundaries(adj, S); K = max(cl)
    rk = {k: _rank_mod_p(B[k], p) for k in range(2, K + 1)}
    return [len(cl[k]) - (rk[k] if k >= 2 else 1) - rk.get(k + 1, 0) for k in range(1, K + 1)]

def acyclic_Z(adj, S=None):
    return all(r == 0 and not t for r, t in reduced_homology_Z(adj, S))

def acyclic_mod_p(adj, S, p=2):
    S = set(S)
    return bool(S) and connected(adj, S) and not any(reduced_betti_mod_p(adj, S, p))

# ------------------------------------------------------------------ permutations, flat connections, pi_1
def compose(p, q): return tuple(q[i] for i in p)        # first p, then q
def inverse(p):
    r = [0] * len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)

def flat_connection(adj, S, voltages, m):
    """Checks that the edge labels define a homomorphism pi_1(Delta(G[S])) -> S_m: every edge
    of G[S] is labelled and the product around every triangle is the identity."""
    S = set(S); vol = {}
    for a, b, p in voltages:
        if a in S and b in S: vol[(a, b)] = tuple(p); vol[(b, a)] = inverse(tuple(p))
    e = tuple(range(m))
    for a in S:
        for b in adj[a] & S:
            if (a, b) not in vol: return None
            if b > a:
                for c in adj[a] & adj[b] & S:
                    if c > b and compose(compose(vol[(a, b)], vol[(b, c)]), vol[(c, a)]) != e: return None
    return vol

def homomorphism_is_nontrivial(adj, S, vol, m):
    """With a flat connection, the induced map pi_1 -> S_m is nontrivial iff some edge keeps a
    non-identity label after gauge-fixing along a spanning tree."""
    S = set(S); root = min(S); phi = {root: tuple(range(m))}; stack = [root]
    while stack:
        u = stack.pop()
        for x in adj[u] & S:
            if x not in phi: phi[x] = compose(phi[u], vol[(u, x)]); stack.append(x)
    e = tuple(range(m))
    for a in S:
        for b in adj[a] & S:
            if compose(compose(phi[a], vol[(a, b)]), inverse(phi[b])) != e: return True
    return False

def holonomy(vol, loop, m):
    h = tuple(range(m))
    for i in range(len(loop)): h = compose(h, vol[(loop[i], loop[(i + 1) % len(loop)])])
    return h

# ------------------------------------------------------------------ reporting
class Report:
    def __init__(self, title): self.ok = True; print("\n== " + title)
    def __call__(self, text, cond):
        self.ok &= bool(cond); print(("  [OK]   " if cond else "  [FAIL] ") + text); return cond
