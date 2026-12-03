```python
from pathlib import Path
from tempfile import mkdtemp
from shutil import which
import numpy as np

def prepare():
    directory = Path(mkdtemp(prefix="iu21-"))
    pc = np.zeros(1 << 21, dtype=np.uint8)
    for j in range(21):
        pc[1 << j:2 << j] = 1 + pc[:1 << j]

    z0 = np.arange(1 << 17, dtype=np.int32)
    D = np.zeros_like(z0)
    for j in range(1,18):
        D = np.maximum(D, 2*pc[z0 & ((1<<j)-1)].astype(np.int32)-j)
    zz,uu,vv = [],[],[]
    for u in range(3):
        for v in range(3):
            t = z0[(D>=2*u) & (D+17-2*pc[z0].astype(np.int32)>=2*v)]
            zz.append(t)
            uu.append(np.full_like(t,u))
            vv.append(np.full_like(t,v))
    z,u,v = map(np.concatenate,(zz,uu,vv))
    ids = 9*z+3*u+v
    perm = ids.argsort()
    ids,z,u,v = (t[perm] for t in (ids,z,u,v))
    m = ((1<<(2-u))-1) | (z<<2) | (((1<<v)-1)<<19)
    size = pc[m].astype(np.int32)
    w = ((1+(u==1).astype(np.int32))*(1+(v==1).astype(np.int32)))
    def cut(k):
        return (pc[m & ((1<<k)-1)]>=k//2+1) & (pc[m>>(k+1)]<=(20-k)//2-1)
    A,B,C = (cut(k) for k in (10,8,12))
    assert w[A].sum()==297992 and w[B].sum()==w[C].sum()==294996

    # Z[y] sums inputs of equal rank lying weakly to the right of y.
    # Move the first one left, then the second, etc.; each comparable
    # pair has exactly one such sequence of moves.
    shift = 22
    F = np.zeros((1<<21,2),dtype=np.int64)
    F[m,A.astype(np.int32)] = (w.astype(np.int64)<<shift)+1
    edges = [[] for _ in range(22)]
    for j in range(19,-1,-1):
        a = np.arange(1<<19,dtype=np.int32)
        a = ((a>>j)<<(j+2)) | (1<<j) | (a & ((1<<j)-1))
        k = pc[a & ((2<<j)-1)]
        for t in range(1,j+2):
            sel = a[k==t]
            if len(sel):
                edges[t].append((sel,1<<j))
    for group in edges:
        for ix,delta in group:
            F[ix] += F[ix+delta]
    del edges

    # Shifted conflict against a rank-t mask y is equivalent to
    # h_y(j) <= j-h_m(j)+T-1 at every prefix, T=max(2,|m|+t-19).
    # The leftmost allowed y uses the first t of (~m union first(T-1,m)).
    take = np.zeros((2048,22),dtype=np.int32)
    bit = np.arange(2048,dtype=np.int32)
    for k in range(1,22):
        take[:,k] = take[:,k-1] | (bit & -bit)
        bit &= bit-1
    def first(x,k):
        lo = x & 1023
        return take[lo,k] | (take[x>>10,np.maximum(0,k-pc[lo].astype(np.int32))]<<10)
    deg = np.zeros((len(m),2),dtype=np.int64)
    for t in sorted(set(size.tolist())):
        allowed = (m^((1<<21)-1)) | first(m,np.maximum(1,size+t-20))
        assert np.all(pc[allowed]>=t)
        deg += F[first(allowed,t)]
    count,weight = deg & ((1<<shift)-1),deg>>shift
    assert np.all(count[A,1]==0)
    assert (w[A]*weight[A,0]).sum()==(w[~A]*weight[~A,1]).sum()
    assert count[A,0].sum()==count[~A,1].sum()

    # Check the degree oracle directly using the supplied middle-walk
    # conflict criterion, independently of the 21-bit dominance transform.
    for i in np.linspace(0,len(m)-1,37,dtype=int):
        d = np.zeros(len(m),dtype=np.int16)
        for j in range(1,18):
            mask = (1<<j)-1
            d = np.maximum(d,int(pc[z[i]&mask])+pc[z&mask].astype(np.int16)-j)
        bad = ((d<u[i]+u) |
               (d+17-int(pc[z[i]])-pc[z].astype(np.int16)<v[i]+v))
        for side,cond in enumerate((~A,A)):
            assert count[i,side]==np.count_nonzero(bad&cond)
            assert weight[i,side]==w[bad&cond].sum()

    # Eight little-endian 32-bit columns; row order is increasing profile ID.
    columns = (ids,m,w,A.astype(np.int32)+2*B.astype(np.int32)+4*C.astype(np.int32),
               count[:,0],weight[:,0],count[:,1],weight[:,1])
    path = directory/"profiles.i32"
    np.column_stack(columns).astype("<i4").tofile(path)
    print("work directory:",directory,"C++ compiler:",which("c++"))
    print("all / anchor / runner-up outsiders / other outsiders (profiles, weight):",
          [(int(sel.sum()),int(w[sel].sum())) for sel in
           (np.ones(len(A),bool),A,(B|C)&~A,~(A|B|C))])
    print("anchor-outsider conflict edges:",int(count[A,0].sum()),
          "weighted pair sum:",int((w[A]*weight[A,0]).sum()))
    print("anchor conflicting outsider counts (min, median, max):",
          int(count[A,0].min()),float(np.median(count[A,0])),int(count[A,0].max()))
    return directory

work21 = prepare()
```
