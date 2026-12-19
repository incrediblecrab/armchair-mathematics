```python
from itertools import product
from collections import Counter

# F4 = F2[a]/(a^2+a+1), digit i+2j denotes i+j*a.
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I = (None,1,3,2)
def trim(f):
    while f and not f[-1]:
        f.pop()
    return f
def axpy(f,v,g,h=0):
    z = f[:] + [0]*max(0,len(g)+h-len(f))
    for j,x in enumerate(g,h):
        z[j] ^= M[v][x]
    return trim(z)
def mul(f,g):
    z = []
    for i,x in enumerate(g):
        z = axpy(z,x,f,i)
    return z
def divrem(f,g):
    f = f[:]
    q = [0]*max(0,len(f)-len(g)+1)
    while len(f) >= len(g):
        j = len(f)-len(g)
        q[j] = M[f[-1]][I[g[-1]]]
        f = axpy(f,q[j],g,j)
    return trim(q),f
def monic(f):
    return [M[I[f[-1]]][x] for x in f]

irreducibles = []
for d in range(1,5):
    for lo in product(range(4),repeat=d):
        h = list(lo)+( [1] )
        if all(divrem(h,g)[1] for g in irreducibles if 2*(len(g)-1)<=d):
            irreducibles.append(h)
def factor(b):
    h = monic(b)
    factors = []
    for g in irreducibles:
        while len(g) <= len(h):
            quo,rem = divrem(h,g)
            if rem:
                break
            factors.append(tuple(g))
            h = quo
    assert h == [1]
    return factors
def peel(A,b):
    letters = []
    for j in range(10,0,-1):
        if len(A) != j//2+1 or len(b) != (j+1)//2:
            return None
        if j%2:
            v = M[b[-1]][I[A[-1]]]
            b = axpy(b,v,A)
        else:
            v = M[A[-1]][I[b[-1]]]
            A = axpy(A,v,b,1)
        letters.append(v)
    assert A == [1] and not b and all(letters)
    return letters[::-1]
def replay(w,k):
    l,r = [0]*(k+1),[0]*(k+1)
    seen = [set(),set()]
    for idx,v in enumerate(w+w):
        side = idx%2
        a,other = (r,l) if side else (l,r)
        seen[side].add(tuple(a))
        a[0] ^= v
        for i in range(2,k+1):
            h = M[r[0]][l[i-2]] if i%4>=2 else M[l[0]][r[i-2]]
            a[i] = h^other[i]
            if i==2 and not side:
                a[1] = a[2]
        assert l[1]==l[2] and not r[1]
        assert all(l[i]^r[i] == (M[r[0]][l[i-2]] if i%4>=2 else M[l[0]][r[i-2]]) for i in range(2,k+1))
    v = (sum(x!=0 for x in l+r),len(seen[0]),len(seen[1]))
    assert v == (0,10,10)
    return v

def census(const):
    pairs,legal = Counter(),Counter()
    first = {}
    factors = {}
    for mid in product(range(4),repeat=3):
        for top in (1,2,3):
            b = [const]+list(mid)+[top]
            ff = factor(b)
            kind = (tuple(sorted(len(x)-1 for x in ff)),len(ff)==len(set(ff)))
            factors[tuple(b)] = (kind,ff)
    for ds in product(range(4),repeat=4):
        D = trim([1]+list(ds))
        A = axpy(D,1,[1],5)
        ad = mul(A,D)
        assert ad[0] == 1
        for key,(kind,ff) in factors.items():
            b = list(key)
            c,rem = divrem(ad[1:],b)
            if rem:
                continue
            pairs[kind] += 1
            w = peel(A,b)
            if not w:
                continue
            aa,bb,cc,dd = [1],[],[],[1]
            for j,v in enumerate(w):
                if j%2:
                    aa,cc = axpy(aa,v,bb,1),axpy(cc,v,dd)
                else:
                    bb,dd = axpy(bb,v,aa),axpy(dd,v,cc,1)
            assert (aa,bb,cc,dd)==(A,b,c,D)
            checks = [replay(w,k) for k in (15,16)]
            legal[kind] += 1
            first.setdefault(kind,(D,b,ff,w,checks))
    print("b(0)",const,"divisors vs legal by (orbit lengths, squarefree):",
          [(k,pairs[k],legal[k]) for k in sorted(pairs)],flush=True)
    for k in sorted(first):
        print("first",k,"D,b,monic factors,w,(residual support,L,R) at k=15,16",first[k],flush=True)
    return legal

legal = census(1)
if not sum(legal.values()):
    print("Checking boundary b(0)=0 separately; not a distinct-nonzero-node certificate.")
    census(0)
```
