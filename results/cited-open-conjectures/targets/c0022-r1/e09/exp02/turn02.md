```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import reduce
import sympy as sp

# Compute all q at once. In X=q-2 the gallery transition multipliers
# 1, q_s, q_s-1 have nonnegative integer coefficients.
S = range(4)
C = ((2,-1,0,0),(-1,2,-1,0),(0,-2,2,-1),(0,0,-1,2))
I = tuple(tuple(int(i == j) for i in S) for j in S)
elts, ix, words, right = [I], {I:0}, [()], []
for u,g in enumerate(elts):
    row = []
    for s in S:
        h = tuple(tuple(g[j][i]-C[s][j]*g[s][i] for i in S) for j in S)
        if h not in ix:
            ix[h] = len(elts)
            elts.append(h)
            words.append(words[u]+(s,))
        row.append(ix[h])
    right.append(row)
lens = list(map(len, words))
N = len(elts)
assert (N,max(lens)) == (1152,24)
def follow(w):
    return reduce(lambda t,s:right[t][s], w, 0)
inv = [follow(reversed(w)) for w in words]
left = [[inv[right[inv[t]][s]] for s in S] for t in range(N)]
exps = [sum(1+(s>=2) for s in w) for w in words]

def partition(J):
    orb, blocks = [-1]*N, []
    for r in range(N):
        if orb[r] >= 0:
            continue
        a = len(blocks)
        B = [r]
        orb[r] = a
        for t in B:
            for s in J:
                for v in (left[t][s],right[t][s]):
                    if orb[v] < 0:
                        orb[v] = a
                        B.append(v)
        blocks.append(B)
    return orb, blocks

def ring_row(r, steps, orb, n, p):
    out = [0]*n
    for v in steps:
        terms = {r:1}
        for s in words[v]:
            tmp = defaultdict(int)
            for t,coef in terms.items():
                z = right[t][s]
                if lens[z] > lens[t]:
                    tmp[z] += p[s]*coef
                else:
                    tmp[z] += coef
                    tmp[t] += (p[s]-1)*coef
            terms = tmp
        for t,coef in terms.items():
            out[orb[t]] += coef
    return out

Q = sp.Symbol("q")
def poly(n,base):
    # Decode a NONNEGATIVE count first, then subtract polynomials.
    digits = []
    while n:
        n,c = divmod(n,base)
        digits.append(c)
    return sp.Poly.from_list(digits[::-1] or [0], Q, domain=sp.ZZ).shift(-2)

def label(w):
    return ''.join(map(str,w)) or 'e'

summary = Counter()
certs = Counter()
for m in (1,2):
    for omitted in combinations(S,m):
        J = tuple(s for s in S if s not in omitted)
        orb, blocks = partition(J)
        reps = [b[0] for b in blocks]
        n = len(reps)
        for a,r in enumerate(reps[1:],1):
            ai = orb[inv[r]]
            if ai < a or lens[r] > 3:
                continue
            R = {a,ai}
            steps = [t for h in R for t in blocks[h]
                     if all(lens[right[t][s]]>lens[t] for s in J)]
            k3 = sum(3**exps[t] for t in steps)
            assert k3*sum(3**exps[t] for t in blocks[0]) == sum(
                3**exps[t] for h in R for t in blocks[h])
            # At X=1 each row sums to k(3). Hence every coefficient
            # of every entry and every layer subtotal is < base.
            base = k3+1
            q0 = base+2
            par = (q0,q0,q0*q0,q0*q0)
            M = [ring_row(t,steps,orb,n,par) for t in reps]
            k0 = sum(q0**exps[t] for t in steps)
            assert all(sum(row)==k0 for row in M)
            lev = [-1]*n
            lev[0] = 0
            queue = [0]
            for t in queue:
                for z,count in enumerate(M[t]):
                    if count and lev[z] < 0:
                        lev[z] = lev[t]+1
                        queue.append(z)
            if -1 in lev:
                summary["disconnected"] += 1
                continue
            # Support is the same at every q>1: every gallery branch
            # used at q0 has strictly positive multiplicity there as well.
            d = max(lev)
            layers = [[t for t in queue if lev[t]==h] for h in range(d+1)]
            G = sp.Poly(0,Q,domain=sp.QQ)
            diffs = []
            for h,L in enumerate(layers):
                t = L[0]
                for j in range(max(0,h-1),min(d,h+1)+1):
                    vals = [sum(M[v][z] for z in layers[j]) for v in L]
                    if min(vals)==max(vals):
                        continue
                    pt = poly(vals[0],base)
                    for v,val in zip(L[1:],vals[1:]):
                        if val==vals[0]:
                            continue
                        delta = pt-poly(val,base)
                        G = G.gcd(delta.set_domain(sp.QQ))
                        coeff = delta.shift(2).all_coeffs()
                        strict = delta.eval(2)!=0 and (min(coeff)>=0 or max(coeff)<=0)
                        if strict:
                            diffs.append((delta.degree(),h,j,t,v,delta))
            if G.is_zero:
                summary["DR all q",d] += 1
                print("ALL-q survivor",omitted,words[r],d)
                continue
            G = G.monic()
            roots = [z for z in G.ground_roots() if z.is_Integer and z>=2]
            summary["connected",d] += 1
            if roots:
                summary["exceptional integer q"] += len(roots)
            certs[str(sp.factor(G.as_expr()))] += 1
            if diffs:
                _,h,j,t,v,delta = min(diffs,key=lambda e:e[:5])
                wit = (h,j,label(words[reps[t]]),label(words[reps[v]]),
                       str(sp.factor(delta.as_expr())))
            else:
                wit = None
            print("omitted,w,d; (layer,count-to,orb1,orb2,difference); exceptional q:",
                  label(omitted),label(words[r]),d,wit,roots)
print("SUMMARY",dict(summary))
print("Monic gcd of all layer-equitability discrepancies per connected move:",dict(certs))
```
