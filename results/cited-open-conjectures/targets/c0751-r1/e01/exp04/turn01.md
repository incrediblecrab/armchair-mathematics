```python
from itertools import combinations
from collections import Counter
import sympy as sp

X = sp.symbols("X")
f = sp.Poly(X**4-X**3-4*X**2+4*X+1, X)
Z, O, T = (0,0,0,0), (1,0,0,0), (0,1,0,0)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def mul(a,b):
    v = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j] += x*y
    for i in (6,5,4):
        for j,c in enumerate((-1,-4,4,1)): v[i-4+j] += c*v[i]
    return tuple(v[:4])
def poly(a): return sum(c*X**i for i,c in enumerate(a))

P = [((2,0,0,0), Z), (T,O)]
for i in range(1,16):
    P.append(tuple(sub(mul(T,a),b) for a,b in zip(P[i],P[i-1])))
assert P[15:17] == P[:2]
P = P[:15]
def diff(i,j): return tuple(sub(a,b) for a,b in zip(P[j],P[i]))
t = neg(P[7][0])  # 2 cos(pi/15)
C = [Z,O]
for k in range(2,8): C.append(sub(mul(t,C[-1]),C[-2]))
g = sp.Poly(X**2+X+2,X,modulus=3)
assert g.is_irreducible and sp.Poly(f.as_expr(),X,modulus=3) == g*g
def red(a): return sp.Poly(poly(a),X,modulus=3).rem(g).as_expr()
print("chord multipliers and residues mod (3,theta^2+theta+2):")
for k in range(1,8): print(k, C[k], red(C[k]))
assert [k for k in range(1,8) if red(C[k])==0] == [5]

I = [i for i in range(15) if i%5]
E = [[] for _ in range(15)]
for i,j in combinations(range(15),2):
    d = (i+j)%15
    a = ((d-1)*8)%15
    e = diff(a,(a+1)%15)
    k = min(j-i,15-j+i)
    v = tuple(mul(C[k],b) for b in e)
    sign = 1 if v == diff(i,j) else -1
    assert (v if sign==1 else tuple(map(neg,v))) == diff(i,j)
    if i in I and j in I: E[d].append((i,j,k,sign))
print("class sizes:", [len(es) for es in E])
print("step-5 pairs:", [(i,j) for es in E for i,j,k,s in es if k==5])
assert all(sum(k==5 for i,j,k,s in es)<=1 for es in E)

# A surviving box needs the support of the height-difference polynomial
# for a step-5 pair to be zero modulo the above prime ideal. Its fibers
# on each coordinate axis are translates of the support of [a](x)[b](x)
# over F2, where [n]=1+x+...+x^(n-1). Check the resulting size rule.
def support(a,b):
    return [h for h in range(a+b-1)
            if (min(a-1,h)-max(0,h-b+1)+1)%2]
for a in range(1,65):
    for b in range(1,65):
        ok = all(h%3==0 for h in support(a,b))
        assert ok == ((a,b)==(1,1) or (a==2 and b%3==0) or (b==2 and a%3==0))
print("axis rule checked through 64; first coefficients distinguish",
      "(1,b>1), (a,b>=3); [2][b]=1+x^b")

# Singleton columns: enumerate matchings of chords of equal normalized
# lifted slope. Full rank over this residue field certifies full rank in K.
q = next(n for n in range(60001,65000,15) if sp.isprime(n))
zeta = pow(int(sp.primitive_root(q)),(q-1)//15,q)
r = (zeta+pow(zeta,-1,q))%q
def val(a): return sum(x*pow(r,i,q) for i,x in enumerate(a))%q
assert val((-1,-4,4,1)) == pow(r,4,q) and all(val(c) for c in C[1:])
def match(items):
    if not items:
        yield ()
    else:
        for i in range(1,len(items)):
            for rem in match(items[1:i]+items[i+1:]):
                yield ((items[0],items[i]),)+rem
def rows(es):
    v = []
    for i,j,k,s in es:
        inv = pow(s*val(C[k])%q,-1,q)
        v.append(tuple(inv*((h==j)-(h==i))%q for h in I[3:]))
    return [tuple(tuple((x-y)%q for x,y in zip(a,b)) for a,b in m)
            for m in match(v)]
def augment(B,rs):
    B = list(B)
    for row in rs:
        for p,w in B:
            if row[p]:
                a = row[p]
                row = tuple((x-a*y)%q for x,y in zip(row,w))
        p = next((i for i,x in enumerate(row) if x),None)
        if p is None: continue
        if len(B)==8: return None
        a = pow(row[p],-1,q)
        row = tuple(x*a%q for x in row)
        B = [(j,tuple((x-w[p]*y)%q for x,y in zip(w,row)) if w[p] else w)
             for j,w in B]
        B.append((p,row))
        B.sort()
    return tuple(B)
states = {()}
print("singleton rank certificate: prime, root, pinned vertices:",q,r,I[:3])
for d in sorted(range(15),key=lambda d:(len(E[d]),d)):
    opts = rows(E[d])
    states = {b for B in states for opt in opts if (b:=augment(B,opt)) is not None}
    print("class",d,"remaining distinct rank-deficient row spaces",
          sorted(Counter(map(len,states)).items()),flush=True)
    if not states: break
```

