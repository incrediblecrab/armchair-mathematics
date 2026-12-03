```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pysat.solvers import Solver

# At k=1, test the four residual nontrivial reciprocal forms with
# the tail and apex identities imposed in BOTH coordinate orders.
def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def rev(a):
    return ((a & 1)<<1) | (a>>1)

def outer(a,b):
    c,e = rev(b),rev(a)
    def cols(u,v):
        return tuple(mul(t,mul(h,h)) for h in (u,v) for t in (a,b))
    return cols(a,b),cols(c,e)

def points(cols):
    return {(-5+3*i,-5+3*j) for i,col in enumerate(cols)
            for j in range(4) if (col>>j)&1}

mid = [(x,z) for x in range(-11,12,2) if x!=1
             for z in range(-11,12,2) if z!=1]
idx = {p:i for i,p in enumerate(mid)}

def single_axis(A,B,swap):
    H = defaultdict(int)
    for i,(x,z) in enumerate(mid):
        for v,h in A:
            p = (h+z,v+x) if swap else (v+x,h+z)
            H[p] ^= 1<<i
        for v,h in B:
            p = (h-z,v-x) if swap else (v-x,h-z)
            H[p] ^= 1<<i
    rows = [v for (s,w),v in H.items() if not -6<=s<=5]
    for s in (-6,5,-3,2):
        for w in range(-24,25):
            p = (-1-2*w,-1-2*s) if swap else (-1-2*s,-1-2*w)
            rows.append(H[s,w] ^ ((1<<idx[p]) if p in idx else 0))
    return rows

def study(a,b):
    ac,bc = outer(a,b)
    A,B = points(ac),points(bc)
    rows = single_axis(A,B,False)+single_axis(A,B,True)
    n = len(mid)
    piv = {}
    def reduce_row(v):
        while v and (p:=v.bit_length()-1) in piv:
            v ^= piv[p]
        return v
    for v in rows:
        v = reduce_row(v)
        if v:
            piv[v.bit_length()-1]=v
    rank = len(piv)
    with Solver(name='g3') as sol:
        top = n
        def parity(v,rhs):
            nonlocal top
            bits = [i+1 for i in range(n) if (v>>i)&1]
            if not bits:
                if rhs:
                    sol.add_clause([])
                return
            x = bits[0]
            for y in bits[1:]:
                top += 1
                for l in ([x,y,-top],[-x,-y,-top],[-x,y,top],[x,-y,top]):
                    sol.add_clause(l)
                x = top
            sol.add_clause([x if rhs else -x])
        for v in piv.values():
            parity(v,0)
        parity((1<<n)-1,(len(A)+len(B)+1)%2)
        for j in (0,1):
            for h in sorted({p[j] for p in mid}):
                sol.add_clause([i+1 for i,p in enumerate(mid) if p[j]==h])
        feasible = sol.solve()
        if not feasible:
            print("U",(a,b),"joint four-apex rank",rank,"full/even UNSAT")
            return
        model = set(sol.get_model())
        m = sum(1<<i for i in range(n) if i+1 in model)
        S = ({(-x,-1,-z) for x,z in A}|{(x,1,z) for x,z in B}|
             {(-1,2,-1)}|{(x,0,z) for i,(x,z) in enumerate(mid) if m>>i&1})
        L = {-h for v,h in A if v==1}
        C = {z for x,y,z in S if x==-1 and y==0}
        lm = min(C)-max(L),max(C)-min(L)
        mt = (-1-max(C))//2,(-1-min(C))//2
        w = min(lm[0],mt[0]) if lm[0]!=mt[0] else max(lm[1],mt[1])
        u = (23+3*abs(w),-w,1)
        levels = len({u[0]*x+u[1]*y+z for x,y,z in S})
        assert levels%2 and not len(S)%2
        print("U",(a,b),"joint four-apex rank",rank,"full/even SAT",
              "A,B",ac,bc,"middle",hex(m),"N,u,m",len(S),u,levels)

for a,b in ((1,3),(3,1),(2,3),(3,2)):
    study(a,b)

# Width certificate used after the s=0 cancellation; polynomial widths
# add on multiplication. Columns are wL,wC,w(t0),w(b),w(a),w(t1).
from sympy import Matrix
E = Matrix([[2,1,0,0,0,0], [1,0,-1,-2,0,0], [0,0,-1,-1,1,1]])
print("nonnegative width certificate (all entries strictly positive):",
      tuple(Matrix([[2,-2,1]])*E))
```
