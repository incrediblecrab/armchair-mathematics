```python
from collections import Counter, defaultdict
from sympy import primerange

def product(f, g):
    c = Counter()
    for i, u in f.items():
        for j, v in g.items():
            c[i+j] += u*v
    return {i: u for i, u in c.items() if u}

def acf(f):
    c = Counter()
    for i, u in f.items():
        for j, v in f.items():
            if i >= j:
                c[i-j] += u*v
    return {i: u for i, u in c.items() if u}

def assemble(L, R, D):
    assert max(L) + max(R) < D
    return {**L, **{D-i: v for i, v in R.items()}}

choices = defaultdict(list)
for u in (-1, 0, 1, 2):
    for v in (-1, 0, 1, 2):
        choices[u+2*v].append((u, v, u*u+v*v, (u not in (0,1)) + (v not in (0,1))))
assert {(u,v,e) for u,v,_,e in choices[0]} == {(0,0,0),(2,-1,2)}

primes = list(primerange(503, 20001))
for a,b in ((3,5),(3,7),(3,11),(5,7),(5,11),(7,11)):
    m = a*b
    A = {0:1, a:1, b:1, a+b:1}
    B = Counter(A)
    for k in (0,m):
        B.update({k:1,k+1:2,k+2:1})
    C = product(B,A)
    states = [({0:2},{0:1},5,0)]
    for j in range(1,251):
        nxt = []
        for L,R,q,e in states:
            rem = C.get(j,0) - sum(u*R.get(j-i,0) for i,u in L.items())
            for u,v,cost,extra in choices[rem]:
                t, s = q+cost, e+extra
                if s <= 2 and t+(2-s) <= 22:
                    nxt.append(({**L,j:u} if u else L, {**R,j:v} if v else R, t,s))
        states = nxt
        assert states
        # The complete prefix products now agree at EVERY degree, not just through j.
        # At a first later nonzero pair the residual is zero; (2,-1) needs two exceptions.
        if all(e >= 1 and product(L,R) == C for L,R,q,e in states):
            break
    else:
        raise AssertionError(("unlocked",m))
    assert any(L == B and R == A for L,R,_,_ in states)
    matches = nontrivial = rejected = 0
    for p in primes:
        D = p+a+b
        assert D % 2 == 1 and j <= D//2 and max(B) <= D//2 and max(A) <= D//2
        F = assemble(B,A,D)
        target = acf(F)
        assert {D-k:w for k,w in target.items() if 2*k>D} == C
        for L,R,q,e in states:
            H = assemble(L,R,D)
            c = acf(H)
            assert {D-k:w for k,w in c.items() if 2*k>D} == C
            assert c[0] == q
            if c == target:
                matches += 1
                nontrivial += H != F
                if H != F:
                    print("FULL MATCH",m,p,sorted(H.items()),flush=True)
            else:
                rejected += 1
                assert q != target[0]
    print("m",m,"lock depth",j,"states (squared norm, exceptions, H(1))",
          sorted((q,e,sum(L.values())+sum(R.values())) for L,R,q,e in states),
          "full matches",matches,"nontrivial",nontrivial,"rejected at lag zero",rejected,
          flush=True)
```
