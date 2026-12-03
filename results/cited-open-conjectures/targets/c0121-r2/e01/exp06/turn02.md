```python
import numpy as np
from math import comb

# Set u=ae, v=be and multiply the numerator by e^r. At fixed A,B,
# E=A+B-r. The block counts give i+t-k=r+t-B and s-j+m=s+t-E,
# independent of i,j. Thus the entire (c,d) table factors as
# (1+c)^g (1+d)^f H(c,d), with g=r+t-B, f=s+t-E.
# H is homogeneous of degree h=s+t+B-E. Its coefficients are encoded by
# H(z,1)=[U^E V^B](1+V(z+1))^r (U+z+1)^s (z+U+UV)^t.
#
# For fixed d-degree D, first multiply H_i by bin(f,D-h+i) pointwise,
# then convolve with bin(g,*). For fixed c-degree C the roles reverse.
# Interval-supported LC of H_i therefore certifies EVERY original slice,
# by the pointwise product and convolution rules for LC sequences.
N = 40
U32 = (1 << 32) - 1
assert 3**N <= np.iinfo(np.uint64).max
terms = [
    [(0,0,0),(0,1,1),(0,1,0)],
    [(1,0,0),(0,0,1),(0,0,0)],
    [(0,0,1),(1,0,0),(1,1,0)],
]
def step(p, ts):
    shape = tuple(p.shape[j]+max(u[j] for u in ts) for j in range(3))
    out = np.zeros(shape, dtype=np.uint64)
    for u in ts:
        out[tuple(slice(k,k+n) for k,n in zip(u,p.shape))] += p
    return out

def diagnose(p,r,s,t,E,B):
    A = E+r-B
    g,f,h = r+t-B,s+t-E,s+t+B-E
    H = list(map(int,p[E,B,:h+1]))
    print("H obstruction", (r,s,t), "A,B,E", (A,B,E), "H", H)
    table = np.zeros((h+g+1,h+f+1), dtype=object)
    for i,w in enumerate(H):
        if w:
            for j in range(g+1):
                for k in range(f+1):
                    table[i+j,h-i+k] += w*comb(g,j)*comb(f,k)
    shift = (r+s,r+t,r+t,s+t,s+t)
    for ax,lines in [("c",table.T),("d",table)]:
        for index,line in enumerate(lines):
            nz = np.flatnonzero(line)
            if len(nz) and (len(nz)!=nz[-1]-nz[0]+1 or
                            any(y*y<x*z for x,y,z in zip(line,line[1:],line[2:]))):
                print("ORIGINAL obstruction", ax, "fixed other numerator index",index,
                      "full line from numerator exponent zero",line.tolist(),
                      "subtract denominator vector",shift,flush=True)
                return
    print("This H obstruction is NOT an original-slice witness.",flush=True)

stats = [[0,0,0,0] for _ in range(N+1)]
def inspect(p,r,s,t):
    n = r+s+t
    st = stats[n]
    st[0] += 1
    assert int(p.sum(dtype=np.uint64)) == 3**n
    pos = p != 0
    lengths = pos.sum(axis=-1)
    st[1] += int(np.count_nonzero(lengths))
    starts = pos[:,:,0].astype(int) + ((~pos[:,:,:-1]) & pos[:,:,1:]).sum(axis=-1)
    if np.any(starts > 1):
        E,B = map(int,np.argwhere(starts > 1)[0])
        diagnose(p,r,s,t,E,B)
        raise SystemExit
    if n < 2:
        return
    x,y,z = p[:,:,:-2],p[:,:,1:-1],p[:,:,2:]
    active = (x!=0) & (z!=0)
    st[2] += int(np.count_nonzero(active))
    lhs,rhs = y*y,x*z
    if n <= 20 or int(p.max()) <= U32:
        bad = active & (lhs < rhs)
        st[3] += int(np.count_nonzero(active & (lhs == rhs)))
    else:
        big = active & ((x | y | z) > U32)
        safe = active & ~big
        bad = safe & (lhs < rhs)
        st[3] += int(np.count_nonzero(safe & (lhs == rhs)))
        if np.any(big):
            yy = y[big].astype(object)
            l,rhsbig = yy*yy,x[big].astype(object)*z[big].astype(object)
            bad[big] = l < rhsbig
            st[3] += int(np.count_nonzero(l == rhsbig))
    if np.any(bad):
        E,B,_ = map(int,np.argwhere(bad)[0])
        diagnose(p,r,s,t,E,B)
        raise SystemExit

pr = np.ones((1,1,1), dtype=np.uint64)
for r in range(N+1):
    prs = pr
    for s in range(N-r+1):
        p = prs
        for t in range(N-r-s+1):
            inspect(p,r,s,t)
            if r+s+t < N:
                p = step(p,terms[2])
        if r+s < N:
            prs = step(prs,terms[1])
    if r < N:
        pr = step(pr,terms[0])
print("degree : power triples, nonempty H profiles, positive interior centers, LC equalities")
for n in (10,16,20,25,30,35,40):
    print(n,*stats[n])
print("TOTAL",*map(sum,zip(*stats)), "no H gaps or LC failures; all original slices certified")
```
