```python
import numpy as np

# Certify ordinary determinants and test whether the observed binomial lower
# bounds can themselves certify log-concavity.  With h=s+k-l, 0<=h<=N
# on the support: h counts selected left endpoints and unselected right ones.
B = 8
T = 4*B + 2
shape = (B+1, B+1, 2*B+1, 2*B+1)  # b,d,l,k
F = [(0,0,0,0),(0,1,0,0),(1,0,0,0),(1,0,0,1),
     (1,1,0,0),(1,1,0,1),(1,1,1,1),(1,1,1,2)]
G = [(d,b,k,l) for b,d,l,k in F]
one = np.zeros(shape,dtype=object)
one[0,0,0,0] = 1

def step(P, terms):
    Q = np.zeros_like(P)
    for t in terms:
        dst = tuple(slice(h,n) for h,n in zip(t,shape))
        src = tuple(slice(0,n-h) for h,n in zip(t,shape))
        Q[dst] += P[src]
    return Q

top = one
for _ in range(2*B):
    top = step(step(top,F),G)
pos = top != 0
active = pos[...,:-2] & pos[...,2:]
active[1,1,1,:] = False
b,d,l,km = np.nonzero(active)
k = km+1
idx = b,d,l
m = len(k)

# Pack independent integers as signed base-2^W digits. A sampled coefficient
# is <=8^T, and a difference of total order <=T costs at most a factor 2^T.
# The padding also covers both quadratic factors in the normalized determinant.
width = (7*T + 2*(T+2*B+3).bit_length() + 16 + 7)//8
W = 8*width
half = 1 << (W-1)
signs = int.from_bytes(half.to_bytes(width,'little')*m,'little')
def pack(values):
    return int.from_bytes(b''.join((int(x)+half).to_bytes(width,'little')
                                   for x in values),'little') - signs
def negbits(x):
    return ~(x+signs) & signs
def first_bad(x, bits):
    i = ((bits & -bits).bit_length()-1)//W
    c = ((x+signs) >> (W*i)) % (1<<W) - half
    return (int(b[i]),int(d[i]),int(l[i]),int(k[i]),c)

tables = [[],[]]
samplebad = [0,0]
firstsample = [None,None]
P = one
for r in range(T+1):
    rows = [[],[]]
    Q = P
    for s in range(T-r+1):
        p = Q != 0
        holes = (~p & np.maximum.accumulate(p,axis=-1)
                    & np.maximum.accumulate(p[...,::-1],axis=-1)[...,::-1])
        holes[1,1,1,:] = False
        if holes.any():
            i,j,e,_ = map(int,np.argwhere(holes)[0])
            print("GAP r,s,b,d,l:",(r,s,i,j,e),Q[i,j,e].tolist())
            raise SystemExit
        L,C,R = Q[idx+(km,)],Q[idx+(k,)],Q[idx+(k+1,)]
        A,E = C*C,L*R
        h = s+k-l
        D = (A-E, h*(r+s-h)*A - (h+1)*(r+s-h+1)*E)
        for t in (0,1):
            x = pack(D[t])
            rows[t].append(x)
            nb = negbits(x)
            samplebad[t] |= nb
            if nb and firstsample[t] is None:
                firstsample[t] = (r,s,first_bad(x,nb))
        if samplebad[0]:
            i,j,e,q,det = firstsample[0][2]
            print("COUNTEREXAMPLE r,s,b,d,l,k,D:",(r,s,i,j,e,q,det),Q[i,j,e].tolist())
            raise SystemExit
        if s<T-r:
            Q = step(Q,G)
    for t in (0,1):
        tables[t].append(rows[t])
    if r<T:
        P = step(P,F)

print("All supports gapless on the test triangle; this covers all r,s",
      "since positivity saturates at min(r,b+d),min(s,b+d).")
print("Active (b,d,l,k) polynomials:",m)
for t,label in enumerate(("ordinary","binomial-normalized")):
    V = tables[t]
    tables[t] = None
    bad,first = 0,None
    for i in range(T+1):
        row = V[0]
        for j in range(T-i+1):
            x = row[0]  # Delta_r^i Delta_s^j D(0,0)
            nb = negbits(x)
            if nb and first is None:
                first = (i,j,first_bad(x,nb))
            bad |= nb
            row = [y-x for x,y in zip(row,row[1:])]
        V = [[y-x for x,y in zip(a,c)] for a,c in zip(V,V[1:])]
    print(label,": Newton-nonnegative",m-bad.bit_count(),"of",m,
          "| sample-negative polynomials",samplebad[t].bit_count(),
          "| first negative Newton coefficient",first,
          "| first negative sample",firstsample[t])
```
