"""Section 4 (Lemma 4.1): Gamma(P) is a flag triangulation of the presentation complex K_P.

Rebuilds Gamma(P_T) and Gamma(P_I) from the presentations alone, checks that they coincide with
the graphs stored in data/examples.json, and checks that the clique complex has exactly the
triangles of the subdivided 2-cells (and no clique on four vertices), with the vertex, edge and
triangle counts stated in Lemma 4.1."""
import json, sys
from common import graph, cliques, Report

def gamma(gens, relators):
    names = ['o']; edges = set(); tris = set()
    def E(a, b): edges.add(frozenset((a, b)))
    loops = {x: ['o'] + [f"{x}{k}" for k in (1, 2, 3)] for x in gens}
    for x in gens:
        names += loops[x][1:]
        for k in range(4): E(loops[x][k], loops[x][(k + 1) % 4])
    for r, word in enumerate(relators):
        p = []
        for x, s in word:
            L = loops[x]; p += [L[k] for k in range(4)] if s == 1 else [L[(-k) % 4] for k in range(4)]
        m = len(p); q = [f"r{r}q{i}" for i in range(m)]; c = f"r{r}c"; names += q + [c]
        for i in range(m):
            j = (i + 1) % m
            for a, b in ((q[i], q[j]), (c, q[i]), (p[i], q[i]), (p[j], q[i])): E(a, b)
            tris |= {frozenset((c, q[i], q[j])), frozenset((p[i], p[j], q[i])), frozenset((p[j], q[i], q[j]))}
    return names, edges, tris

def check(label, block, exclude=()):
    R = Report(f"Lemma 4.1 for {label}")
    P = block["presentation"]; gens = P["generators"]; rels = [[(x, s) for x, s in w] for w in P["relators"]]
    names, edges, tris = gamma(gens, rels)
    stored = {frozenset((block["names"][a], block["names"][b])) for a, b in block["edges"]}
    stored = {e for e in stored if not (e & set(exclude))}
    R(f"the stored graph (minus {list(exclude) or 'nothing'}) equals Gamma(P) rebuilt from the presentation",
      stored == edges and set(block["names"]) - set(exclude) == set(names))
    adj = graph(names, [tuple(e) for e in edges]); cl = cliques(adj)
    found = {frozenset(c) for c in cl.get(3, [])}
    g, L = len(gens), sum(len(w) for w in rels)
    R(f"clique triangles = triangles of the subdivided 2-cells; no 4-cliques", found == tris and 4 not in cl)
    R(f"counts: {len(names)} vertices = 1+3g+sum(4l+1), {len(edges)} edges = 4g+16 sum l, "
      f"{len(found)} triangles = 12 sum l", len(names) == 1 + 3 * g + sum(4 * len(w) + 1 for w in rels)
      and len(edges) == 4 * g + 16 * L and len(found) == 12 * L)
    return R.ok

if __name__ == "__main__":
    D = json.load(open("data/examples.json"))
    ok = check("P_T (graph X = G_T - v)", D["G_T"], exclude=("v",)) & check("P_I (graph K0)", D["K0"])
    sys.exit(0 if ok else 1)
