```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import base64, zlib, shutil, importlib.util
import networkx as nx

# High-L certificate. Coordinates are a=1/L, p=L/n, u=(L-t)/L.
# Outside the initial rectangle is impossible: n>2L+1 and u^2<2a.
def sqrt_up(x):
    assert x >= 0
    S = 1 << 32
    k = isqrt(x.numerator * S*S // x.denominator)
    return Q(k + (k*k*x.denominator < x.numerator*S*S), S)

def rejection(box):
    a0,a1,p0,p1,u0,u1 = box
    # j=2p. E=sum_{i>=3} ((lambda_i+j)/L)^2 satisfies E+u^2 < B.
    B = 2*a1*(1-2*p0*(1-u1)) - 8*(p0*a0)**2
    if B <= u0*u0:
        return "T"
    E = B-u0*u0
    H = 1+2*p1*a1+sqrt_up(E)
    # F=||(A+jI)(A-LI)||_F^2/L^4. Two upper bounds, preserving
    # cancellation of u^2 in the first and the smaller t term in the second.
    F = min(H*H*B, (1-u0+2*p1*a1)**2*u1*u1 + H*H*E)
    # Row inequality + Jensen + n*delta > t^2/4.
    xl = max(Q(0), 1+(1-2*p1)*a0-2*sqrt_up(F)/(1-u1))
    xh = min(Q(1), 2*p1*(1-u0+a1))  # x=c/L
    if xl > xh:
        return "J"
    r = p0*(1-u1)/2  # sqrt(delta/b) >= r
    rho = (1+r*r)/(1+r)**2
    if 4*(p0*xl)**2 >= rho:
        return "D"
    # V<=L^2-c^2 and R >= n/2*(1-rho*V/(c^2+V)).
    if 1-rho*(1-xl*xl) >= 2*p1*(1-u0+a1):
        return "R"
    # For y=V/L^2, maximize (rho/(2*p^2*(x^2+y))-2)*y over y>=0.
    # This gives 2*(sqrt(rho)/(2p)-x)_+^2. Compression supplies
    # the additional slack (c+1-n/2)^2, even dropping its last trace term.
    if 2*max(Q(0),sqrt_up(rho)-2*p0*xl)**2 <= max(Q(0),1-2*p1*(xh+a1))**2:
        return "C"
    return None

def children(box, k):
    i = {"P":2, "U":4}[k]
    mid = (box[i]+box[i+1])/2
    left, right = list(box), list(box)
    left[i+1] = right[i] = mid
    return tuple(left),tuple(right)

def cover(lo,hi,maxdepth):
    root = (Q(1,hi),Q(1,lo),Q(0),Q(1,2),Q(0),Q(1,4))
    assert 2*root[1] <= root[5]**2
    def build(box,depth):
        reason = rejection(box)
        if reason: return reason
        if depth == maxdepth: return "?"
        k = "P" if depth%2==0 else "U"
        l,r = children(box,k)
        return k+build(l,depth+1)+build(r,depth+1)
    tree = build(root,0)
    it = iter(tree)
    open_boxes = []
    def verify(box):
        k = next(it)
        if k not in "PU":
            if k=="?":
                open_boxes.append(box)
            else:
                assert rejection(box)==k
            return
        l,r = children(box,k)
        i = 2 if k=="P" else 4
        assert l[i]==box[i] and l[i+1]==r[i] and r[i+1]==box[i+1]
        assert all(l[h]==box[h]==r[h] for h in range(6) if h not in (i,i+1))
        verify(l); verify(r)
    verify(root)
    assert next(it,None) is None
    print("L",lo,hi,"preorder histogram",dict(Counter(tree)),
          "zlib/base64 preorder",base64.b64encode(zlib.compress(tree.encode(),9)).decode())
    if open_boxes:
        print("first open closed box [a,p,u]:",tuple(map(str,open_boxes[0])),
              "; every other open box is explicitly encoded by ? in the preorder")
    return not open_boxes

cover(65,1800,14)
cover(32,65,12)

# First finite batch: independent graph-atlas representatives.
# q is always nonintegral, so no leading principal minor of qI-A is zero
# (every principal adjacency matrix has monic integral characteristic polynomial).
def above(rows, qnum, S):
    assert qnum % S
    n=len(rows)
    M=[[qnum if i==j else -S*((rows[i]>>j)&1) for j in range(n)] for i in range(n)]
    prev=1
    neg=0
    for k in range(n):
        d=M[k][k]
        assert d
        neg += (d<0)!=(prev<0)
        for i in range(k+1,n):
            for j in range(i,n):
                z=M[i][j]*d-M[i][k]*M[k][j]
                v,rem=divmod(z,prev)
                assert rem==0
                M[i][j]=M[j][i]=v
        prev=d
    return neg

def finite(G):
    rows=[sum(1<<j for j in G[i]) for i in range(len(G))]
    products=[len(G[i])*len(G[j]) for i,j in G.edges()]
    for bits in (10,20,40):
        S=1<<bits
        lows=[isqrt(S*S//k) for k in products]
        a=sum(lows)
        b=a+sum(k*z*z!=S*S for k,z in zip(products,lows))
        a-=a%S==0
        b+=b%S==0
        if above(rows,a-S,S)<=1:
            return "pass",bits
        if above(rows,b-S,S)>=2:
            return "violation",(rows,a,b,S,above(rows,b-S,S))
    return "unresolved",rows

counts=Counter()
for G in nx.graph_atlas_g():
    if len(G)<2 or G.number_of_edges()>16 or not nx.is_connected(G):
        continue
    outcome,data=finite(G)
    counts[len(G),outcome]+=1
    if outcome!="pass":
        print(outcome,data)
print("atlas n=2..7, m<=16:",sorted(counts.items()))
print("larger enumeration tools:",
      {s:shutil.which(s) for s in ("geng","nauty-geng","g++","c++")},
      {s:bool(importlib.util.find_spec(s)) for s in ("pynauty","igraph","rustworkx")})
```
