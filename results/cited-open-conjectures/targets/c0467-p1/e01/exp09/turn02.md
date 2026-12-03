```python
from itertools import permutations
from collections import Counter
from math import prod, factorial, comb
from fractions import Fraction

G = [tuple((-1 if m >> i & 1 else 1)*p[i] for i in range(4))
     for p in permutations(range(1,5)) for m in range(16)]
e = G[0]
def mul(g,h):
    return tuple((1 if j>0 else -1)*g[abs(j)-1] for j in h)
def typ(g):
    pos,neg,seen = [],[],set()
    for i in range(4):
        if i in seen: continue
        j,sg,l = i,1,0
        while j not in seen:
            seen.add(j)
            sg *= 1 if g[j]>0 else -1
            j = abs(g[j])-1
            l += 1
        (pos if sg==1 else neg).append(l)
    return tuple(sorted(pos)),tuple(sorted(neg))
ts = list(dict.fromkeys(map(typ,G)))
size = Counter(map(typ,G))
def powers(g):
    x,h = e,[]
    while not h or x!=e:
        h.append(x)
        x=mul(g,x)
    return h
C = [powers(next(g for g in G if typ(g)==t)) for t in ts]
order = sorted(range(20),key=lambda j:-len(C[j]))
marks = [[384*sum(typ(h)==t for h in H)//(size[t]*len(H)) for H in C] for t in ts]
def cyclic(v):
    v = list(map(Fraction,v))
    x = [0]*20
    for j in order:
        x[j] = v[j]/marks[j][j]
        for i in range(20): v[i] -= marks[i][j]*x[j]
    assert not any(v)
    return x
def vol(s,a):
    return [factorial(s*len(p))*(2*a)**(s*len(p))*2**(s*len(n))*prod(p)**s
            // (2 if any(i%2 for i in p) else 1) for p,n in ts]
print("cyclic diagonal", [marks[j][j] for j in range(20)])
for s in range(1,13):
    for a in range(1,4):
        x=cyclic(vol(s,a))
        print("s,a",s,a,"negative indices", [i for i,y in enumerate(x) if y<0],
              "fractional parts",[(i,str(y%1)) for i,y in enumerate(x) if y.denominator!=1])

# Character tables of S_m, m<=4, indexed by cycle lengths in increasing order.
stab = {
():[1],(1,):[1],
(1,1):[1,1],(2,):[1,-1],
(1,1,1):[1,2,1],(1,2):[1,0,-1],(3,):[1,-1,1],
(1,1,1,1):[1,3,2,3,1],(1,1,2):[1,1,0,-1,-1],
(1,3):[1,0,-1,0,1],(2,2):[1,-1,2,-1,1],(4,):[1,-1,0,1,-1]}
irr = []
for m in range(5):
    for i in range(len(stab[(1,)*m])):
        for j in range(len(stab[(1,)*(4-m)])):
            row=[]
            for p,n in ts:
                lengths=p+n
                z=0
                for mask in range(1<<len(lengths)):
                    a=tuple(sorted(l for k,l in enumerate(lengths) if mask>>k&1))
                    if sum(a)!=m: continue
                    b=tuple(sorted(l for k,l in enumerate(lengths) if not(mask>>k&1)))
                    sign=(-1)**sum(not(mask>>k&1) for k in range(len(p),len(lengths)))
                    z+=sign*stab[a][i]*stab[b][j]
                row.append(z)
            irr.append(row)
assert len(irr)==20 and all(sum(x*y*size[t] for x,y,t in zip(u,v,ts))==384*(i==j)
     for i,u in enumerate(irr) for j,v in enumerate(irr))
def numerator(s,a):
    d=4*s
    rows=[]
    for p,n in ts:
        R=s*len(p)
        O=s*sum(l%2 for l in p)
        # Exact denominator cancellation for the only possible alternating term.
        if a*O%2:
            assert s*(sum(l%2==0 for l in p)+sum(l%2 for l in n))>=R-O+1
        D=[1,-1]
        for l,sg in [(l,1) for l in p]*s+[(l,-1) for l in n]*s:
            D=[x-sg*y for x,y in zip(D+[0]*l,[0]*l+D)]
        N=[((2*a*k+1)**R+(-1)**(a*k*O)*(2*a*k+1)**(R-O))//2 for k in range(d+1)]
        rows.append([sum(D[j]*N[k-j] for j in range(k+1)) for k in range(d+1)])
    assert [sum(row) for row in rows]==vol(s,a)
    mult=[[sum(u[i]*size[t]*rows[i][k] for i,t in enumerate(ts)) for u in irr]
          for k in range(d+1)]
    assert all(v%384==0 for col in mult for v in col)
    return [[x//384 for x in col] for col in mult]
for s,a in [(1,1),(1,3),(2,1),(2,3),(3,1),(3,3),(4,1),(5,1)]:
    z=numerator(s,a)
    print("multiplicity minima by degree",s,a,[min(col) for col in z])
    if (s,a)==(1,1): print("multiplicities by degree",z)
```
