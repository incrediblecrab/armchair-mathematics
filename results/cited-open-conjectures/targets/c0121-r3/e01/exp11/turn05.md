```python
from math import comb
from itertools import permutations
from collections import Counter
import numpy as np

# Complement the s=1 x2 certificate by treating r=1, so that reflection
# certifies BOTH nontrivial directions on the same unbounded family.
def ch(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def A(N,b,d,l,t):
    return ch(N,d)*ch(d,t)*ch(N-t,b-t)*ch(d,l-t)

# A_t counts (B,D,T,C): |B|=b, |D|=d, T subset of B intersect D,
# |T|=t, C subset of D, |C|=l-t. The unique F position must avoid C,
# and contributes an optional z if in B. By marking that position,
# N*d*c_k = [d(N-l)+k(l-k)] A_k + [db-(k-1)(l-k+1)] A_{k-1}.
def scaled_c(N,b,d,l,k):
    return ((d*(N-l)+k*(l-k))*A(N,b,d,l,k)
            +(d*b-(k-1)*(l-k+1))*A(N,b,d,l,k-1))

def H(N,b,d,l,k):
    return ((d*(N-l)+k*(l-k))*(b-k+1)*(d-k+1)*(l-k+1)
            +(d*b-(k-1)*(l-k+1))*k*(N-k+1)*(d-l+k))

def D(N,b,d,l,k):
    p = (k+1)*(N-k)*(d-l+k+1)*(b-k+2)*(d-k+2)*(l-k+2)
    q = k*(N-k+1)*(d-l+k)*(b-k+1)*(d-k+1)*(l-k+1)
    return p*H(N,b,d,l,k)**2-q*H(N,b,d,l,k-1)*H(N,b,d,l,k+1)

F = [(0,0,0,0),(0,1,0,0),(1,0,0,0),(1,0,1,0),
     (1,1,0,0),(1,1,1,0),(1,1,1,1),(1,1,2,1)]
coefs = triples = 0
for N in range(2,11):
    for b in range(N+1):
        for d in range(1,N+1):
            for l in range(2*d+1):
                c = [sum(A(N-1,b-i,d-j,l-v,k-u) for i,j,u,v in F)
                     for k in range(min(b,d)+2)]
                for k,ck in enumerate(c):
                    assert N*d*ck == scaled_c(N,b,d,l,k)
                    coefs += 1
                for k in range(max(0,l-d)+1,min(b,d,l)+1):
                    if k == N:
                        continue
                    p = (k+1)*(N-k)*(d-l+k+1)*(b-k+2)*(d-k+2)*(l-k+2)
                    scale = N*d*(b-k+1)*(d-k+1)*(l-k+1)
                    assert ((c[k]**2-c[k-1]*c[k+1])*p*scale**2
                            == A(N,b,d,l,k)**2*D(N,b,d,l,k))
                    triples += 1
print("r=1: direct identities verified at",coefs,"coefficients and",triples,"determinants")

# If b=N or d=N the slice is a convolution of two interval-supported LC
# sequences: e.g. b=N gives (1+z)^r times the sequence in t with terms
# C(d,t) C(s,l-t) C(N-l+t,d-l+t); d=N instead gives the convolution of
# C(r,j) C(N-j,b-j) with C(b,t) C(s,l-t).
# Otherwise, A_t>0 on [max(0,l-d),min(b,d,l)] and all these k=t occur,
# since C avoids at least one position (d<N). Only one extra k, at the
# right end, is possible. Thus D is needed only for interior k bounded by
# 1<=k<=b,d, 1<=a=l-k+1<=d, and max(b,d)<N.
deg = 16  # H has degree <=5; prefactors have degree <=6.
def simplex(n,budget):
    if not n:
        yield ()
    else:
        for i in range(budget+1):
            for x in simplex(n-1,budget-i):
                yield (i,)+x
grid = list(simplex(5,deg))
ix = {x:i for i,x in enumerate(grid)}
X = np.array(grid,dtype=object).T
trans = []
for ax in range(5):
    ops = []
    for h in range(1,deg+1):
        sel = [i for i,t in enumerate(grid) if t[ax]>=h]
        src = [ix[t[:ax]+(t[ax]-h,)+t[ax+1:]] for i in sel for t in (grid[i],)]
        fac = [(-1)**h*comb(grid[i][ax],h) for i in sel]
        ops.append((np.array(sel),np.array(src),np.array(fac,dtype=object)))
    trans.append(ops)
def newton(vals):
    for ops in trans:
        prev = vals
        vals = prev.copy()
        for sel,src,fac in ops:
            vals[sel] += fac*prev[src]
    return vals

orders = [p+('N',) for p in permutations(('k','a','b','d'))
          if p.index('k')<min(p.index('b'),p.index('d')) and p.index('a')<p.index('d')]
for order in orders:
    def compute(shifts, frozen):
        coords = {}
        v = 1
        for i,name in enumerate(order):
            v = v + shifts[i] + (0 if i in frozen else X[i]) + (name=='N')
            coords[name] = v
        return newton(D(coords['N'],coords['b'],coords['d'],
                        coords['a']+coords['k']-1,coords['k']))
    # Try the whole chamber first. If signs mix, refine a nonnegative
    # increment into its zero face and positive half-line.
    todo = [((0,)*5,frozenset())]
    counts = Counter()
    unresolved = []
    while todo and counts['cells']<120:
        shifts,frozen = todo.pop()
        vals = compute(shifts,frozen)
        counts['cells'] += 1
        neg = np.flatnonzero(vals<0)
        if not len(neg):
            counts['certified leaves'] += 1
            counts['positive Newton coefficients'] += int(np.count_nonzero(vals))
            continue
        ii = int(neg[0])
        choices = [i for i in range(5) if i not in frozen and shifts[i]<2]
        if not choices:
            unresolved.append((shifts,sorted(frozen),grid[ii],vals[ii]))
            continue
        axis = min(choices,key=lambda i:(shifts[i],grid[ii][i]==0,i))
        shift = list(shifts)
        shift[axis] += 1
        todo.extend([(tuple(shift),frozen),(shifts,frozen|{axis})])
    print(order,dict(counts),"unresolved",len(unresolved)+len(todo),unresolved[:1])

# Distinguish the failed stronger condition from the paper's actual one.
from collections import defaultdict
P = {(0,0,0,0):1}
G = [(j,i,v,u) for i,j,u,v in F]
for terms in (F,F,G):
    Q = defaultdict(int)
    for (b,d,k,l),c in P.items():
        for i,j,u,v in terms:
            Q[b+i,d+j,k+u,l+v] += c
    P = Q
seq = [P[2,2,k,2] for k in range(5)]
L,C,R = seq[2:5]
print("r=2,s=1,b=d=l=2: slice k=0..4",seq,
      "ordinary determinant at k=3",C*C-L*R,
      "stronger normalized determinant",2*C*C-6*L*R)
```
