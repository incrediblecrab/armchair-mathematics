```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, accumulate
from math import comb, factorial
import sympy as S

Q, z = S.symbols("q z")
edges = list(combinations(range(4), 2))

def graph(mask):
    c = list(range(4))
    for i, (v, w) in enumerate(edges):
        if mask >> i & 1:
            x, y = c[v], c[w]
            c = [x if t == y else t for t in c]
    closure = sum(1 << i for i, (v,w) in enumerate(edges) if c[v] == c[w])
    return 4-len(set(c)), closure == mask

G = [graph(u) for u in range(64)]
closed = [u for u in range(64) if G[u][1]]
rep = {u.bit_count(): u for u in closed}
assert len(closed) == 15 and set(rep) == {0,1,2,3,6}

@lru_cache(None)
def circuit(a):
    ranks = {}
    for e in range(a):
        for u in range(64):
            s = u.bit_count()
            for j in range(a+2):
                if s-G[u][0]+max(0,j-2) < a-e:
                    ranks["P",e,s+j] = e+s+j
    # K=2 denotes the entire line, not a two-point selection.
    for s,u in rep.items():
        for K in range(3):
            ranks["F",s,K] = a+G[u][0]+K
    nodes = sorted(ranks, key=ranks.get)
    idx = {t:i for i,t in enumerate(nodes)}
    assert nodes[-1] == ("F",6,2)
    rows = []
    for t in nodes:
        kind,b,k = t
        terms = Counter()
        if kind == "P":
            for e in range(b+1):
                for h in range(k+1):
                    sub = ("P",e,h)
                    if sub != t:
                        terms[sub,b,e,0] += comb(k,h)
        else:
            D = rep[b]
            for u in range(64):
                if u & ~D:
                    continue
                s = u.bit_count()
                for j in range(a+2 if k == 2 else k+1):
                    null = s-G[u][0]+max(0,j-2)
                    for e in range(a-null):
                        terms[("P",e,s+j),a,e,j if k==2 else 0] += (
                            1 if k==2 else comb(k,j))
                if G[u][1]:
                    for J in range(k+1):
                        sub = ("F",s,J)
                        if sub != t:
                            terms[sub,a,a,int(k==2 and J==1)] += 1
        row = []
        for (sub,d,e,j), mult in terms.items():
            gap = ranks[t]-ranks[sub]
            assert gap>0 and idx[sub]<idx[t]
            row.append((idx[sub],gap,(d,e,j),mult))
        rows.append((ranks[t],row))
    return rows

@lru_cache(None)
def gamma(a,m,q):
    rows = circuit(a)
    n = q**m
    gauss = {(0,0):1}
    for d in range(1,a+1):
        for e in range(d+1):
            gauss[d,e] = gauss.get((d-1,e-1),0) + q**e*gauss.get((d-1,e),0)
    weights = {(d,e,j):v*comb(n,j) for (d,e),v in gauss.items()
               for j in range(a+2)}
    F = []
    for r,row in rows:
        if not r:
            F.append([1])
            continue
        diff = [0]*(r+2)
        top = r == a+5
        if top:
            correction = [0]*(r+1)
        for i,gap,key,mult in row:
            w = weights[key]*mult*(1 if gap%2 else -1)
            for h,v in enumerate(F[i]):
                u = w*v
                diff[h] += u
                diff[h+gap+1] -= u
                if top:
                    correction[h+gap] -= u
        F.append(list(accumulate(diff[:-1])))
    H = [x+y for x,y in zip(F[-1],correction)]
    assert H.pop()==0 and H==H[::-1]
    p = a+4
    g = []
    for i in range(p//2+1):
        v = H[i]
        g.append(v)
        for j in range(p-2*i+1):
            H[i+j] -= v*comb(p-2*i,j)
    assert not any(H)
    return tuple(g)

def variations(s):
    s = [x for x in s if x]
    return sum(x!=y for x,y in zip(s,s[1:]))

def sturm_sample(g):
    P = S.Poly.from_list(list(reversed(g)),z,domain=S.QQ)
    sf = P.sqf_part()
    chain = sf.sturm()
    signs = lambda x: int(S.sign(x))
    return (P.degree(),sf.degree(),
            variations([signs(f.LC())*(-1)**f.degree() for f in chain]),
            variations([signs(f.TC()) for f in chain]))

def emit_candidate(a,m,q):
    g = gamma(a,m,q)
    p = a+4
    H = [sum(v*comb(p-2*i,j-i) for i,v in enumerate(g) if i<=j<=p-i)
         for j in range(p+1)]
    f = S.Poly.from_list(g[::-1],z,domain=S.QQ)
    print("CANDIDATE a,m,q",a,m,q,"H ascending",H,
          "square-free Sturm descending rows",
          [s.clear_denoms(convert=True)[1].primitive()[1].all_coeffs()
           for s in f.sqf_part().sturm()],flush=True)

for q in (11,101):
    for a in (4,5,6):
        for m in (1,2,4):
            g = gamma(a,m,q)
            result = sturm_sample(g)
            print("sample a,m,q",a,m,q,"deg,sfdeg,V-,V0",result,
                  "gamma="+str(g) if (a,m,q)==(4,1,11) else "",flush=True)
            if result[2]-result[3] < result[1]:
                emit_candidate(a,m,q)
                raise SystemExit

def symbolic_gamma(a,m):
    # Every chain has Gaussian degree <= C(a,2). Only its first step
    # into a full line can depend on n, via a single C(n,j), j<=a+1.
    D = comb(a,2)+m*(a+1)
    scale = factorial(a+1)
    vals = [gamma(a,m,q) for q in range(D+1)]
    X = S.Poly(Q,Q,domain=S.ZZ)
    out = []
    for col in zip(*vals):
        v = [x*scale for x in col]
        newton = []
        for k in range(D+1):
            b,rem = divmod(v[0],factorial(k))
            assert rem == 0
            newton.append(b)
            v = [y-x for x,y in zip(v,v[1:])]
        P = X*0
        for k in reversed(range(D+1)):
            P = P*(X-k)+newton[k]
        out.append(P)
    for q in (11,101,D+2):
        assert tuple(P.eval(q) for P in out)==tuple(scale*x for x in gamma(a,m,q))
    return out,scale

def sturm_endpoints(g):
    # For successive degree drops of one, the ordinary subresultants
    # are unsigned remainders up to positive squares. Correct their signs.
    A = g
    B = [i*g[i] for i in range(1,len(g))]
    pols = [A,B]
    div = S.Poly(1,Q,domain=S.ZZ)
    while len(B)>1:
        b, a = B[-1], A[-1]
        c = b*A[-2] - a*B[-2]
        C = [(b*(b*A[j]-(a*B[j-1] if j else 0))-c*B[j]).exquo(div)
             for j in range(len(B)-1)]
        assert not C[-1].is_zero
        pols.append(C)
        div = b*b
        A,B = B,C
    return [(P[-1]*((-1)**(i//2)),P[0]*((-1)**(i//2)),len(P)-1)
            for i,P in enumerate(pols)]

for a in (4,5,6):
    for m in (1,2,4):
        g,scale = symbolic_gamma(a,m)
        ep = sturm_endpoints(g)
        signs = [(int(S.sign(l.LC())),int(S.sign(c.LC()))) for l,c,k in ep]
        vinf = variations([s*(-1)**k for (s,t),(_,__,k) in zip(signs,ep)])
        vzero = variations([t for s,t in signs])
        B = 11
        while not all(all(x>=0 for x in (P*S.sign(P.LC())).shift(B).all_coeffs())
                      and P.eval(B)!=0 for l,c,k in ep for P in (l,c)):
            B *= 2
        print("ray a,m",a,m,"degrees q",tuple(P.degree() for P in g),
              "leading q coefficients of g",tuple(P.LC()/S.Integer(scale) for P in g),
              "Sturm (LC,TC) signs",signs,"V-,V0",vinf,vzero,
              "all endpoint signs certified for q >=",B,flush=True)
        if vinf-vzero < len(g)-1:
            q = 11
            while q<B: q*=11
            emit_candidate(a,m,q)
            raise SystemExit
        if B>11:
            # Checking signed endpoint values suffices for all integer fields
            # below the shift bound; fall back to specialized Sturm at exceptions.
            gaps = []
            for q in range(11,B):
                if not all(S.sign(l.eval(q))==s and S.sign(c.eval(q))==t
                           for (l,c,k),(s,t) in zip(ep,signs)):
                    r = sturm_sample(gamma(a,m,q))
                    gaps.append((q,r))
                    if r[2]-r[3]<r[1] and len(S.factorint(q))==1:
                        emit_candidate(a,m,q)
                        raise SystemExit
            print("below-bound endpoint exceptions",gaps,flush=True)
```
