```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

# An atom (b,p) stands for x^b (x^2-1)^p. Keep x^2-1 unexpanded.
# Each tensor below is 2^s times the normalized multivariate GF, s its grade.
one = (0,0)
def unit(w):
    return {(one,)*w:1}

@cache
def dd(b,p,r):
    # Divided difference at r ordered nodes, by the product rule.
    if r == 1:
        return {((b,p),):1}
    if not b and not p:
        return {}
    linear = b > 0
    bb,pp = (b-1,p) if linear else (b,p-1)
    terms = [(0,0,int(linear),int(not linear)),(1,None,0,0)] if linear else [
        (0,0,0,1),(1,0,1,0),(1,1,1,0),(2,None,0,0)]
    ans = Counter()
    for skip,axis,db,dp in terms:
        if skip >= r:
            continue
        for atom,c in dd(bb,pp,r-skip).items():
            v = list((one,)*skip + atom)
            if axis is not None:
                a,h = v[axis]
                v[axis] = (a+db,h+dp)
            ans[tuple(v)] += c
    return dict(ans)

def gate(P,I):
    # Sum over all prior weak compositions of the total on I.
    r = len(I)
    ans = Counter()
    for v,c in P.items():
        b = sum(v[i][0] for i in I)
        p = sum(v[i][1] for i in I)
        for out,a in dd(b,p+r-1,r).items():
            z = list(v)
            for i,j in zip(I,out):
                z[i] = j
            ans[tuple(z)] += c*a
    return dict(ans)

@cache
def dif(b,p,j):
    # jth derivative divided by j!, via [h^j](x+h)^b(Y+2xh+h^2)^p.
    ans = Counter()
    for a in range(min(b,j)+1):
        for d in range(min(p,(j-a)//2)+1):
            e = j-a-2*d
            if d+e <= p:
                ans[b-a+e,p-d-e] += comb(b,a)*comb(p,d)*comb(p-d,e)*2**e
    return ans

@cache
def diamond(U,V):
    # The normalized transform of pointwise multiplication of two counts.
    b,p = U
    c,q = V
    ans = Counter()
    for j in range(min(b+2*p,c+2*q)+1):
        for (f,g),v in dif(b,p,j).items():
            for (h,l),w in dif(c,q,j).items():
                ans[f+h,g+l+j] += v*w
    return tuple(ans.items())

def match(P,Q):
    ans = Counter()
    for u,c in P.items():
        for v,d in Q.items():
            for terms in product(*(diamond(a,b) for a,b in zip(u,v))):
                ans[tuple(a for a,_ in terms)] += c*d*prod(w for _,w in terms)
    return dict(ans)

def diag(P):
    grades = {sum(b+2*p for b,p in v) for v in P}
    assert len(grades)==1 and min(P.values())>0
    s, = grades
    g = [0]*(s//2+1)
    for v,c in P.items():
        p = sum(p for _,p in v)
        g[p] += c*4**p
    assert all(c%(2**s)==0 for c in g)
    return tuple(c//(2**s) for c in g)

left = unit(6)
for I in [(0,1),(2,3),(4,5),(0,2)]:
    left = gate(left,I)
base = match(left,gate(unit(6),(0,1,3)))
print("gate word control:",len(base),"positive atoms; gamma",diag(base),flush=True)
cycle = gate(gate(unit(6),(0,2,4)),(1,3,5))
glued = match(base,cycle)
print("cycle m=2:",len(glued),"positive atoms; gamma",diag(glued),flush=True)
assert diag(glued)==(1,70,976,3352,2566,196)

code = {((i,0),(3-i,0),(j,0),(3-j,0)):comb(3,i)*comb(3,j)
        for i in range(4) for j in range(4)}
print("code control:",diag(code))
def tree(edges):
    children = {}
    for z,edge in enumerate(edges,3):
        children.setdefault(tuple(sorted(edge)),[]).append(z)
    def rooted(x,y,z):
        triangle = (x,y,z)
        A = unit(4)  # slack, x, y, z
        for i,j,h in [(0,1,2),(0,2,1),(1,2,0)]:
            v,w = triangle[i],triangle[j]
            for t in children.get(tuple(sorted((v,w))),()):
                Q = rooted(v,w,t)
                # Child shared vertices retain their states; the missing
                # parent's vertex and the parent's slack can be repartitioned.
                R = {}
                for state,c in Q.items():
                    arr = list(state)
                    arr[i+1],arr[j+1],arr[h+1] = state[1:]
                    R[tuple(arr)] = c
                A = match(A,gate(R,(0,h+1)))
        return A
    return match(code,rooted(0,1,2))

seed = ((0,1),(0,2),(1,2))
for edges,expected in [(seed,(1,34,156,120,0)),
                       (seed+((0,3),(2,4),(4,7)),(1,148,3726,24564,45309,19428,834))]:
    P = tree(edges)
    print("tree",edges,"positive atoms",len(P),"gamma",diag(P),flush=True)
    assert diag(P)==expected
```
