```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import base64, zlib, time
import numpy as np
import networkx as nx
from collections import Counter
from itertools import combinations

packet = r"""c-k$}Pixdb7zS`f*ic4y@Lxh{!4FX=`6Tt$90ZT<f{-l8lJDTLJp}aN$p%(10deykcA+^4W<hWdQYLILGvao}_kH5!$HVhxAoC_sec`-2+Yj&Bud>*_*fbtniQ?z`R>6;wy@5(T-=4I~pg8?ung>PwdgDe#y=dnin+}fIHxfNeWm2Eelywi2>rbtF#P&~E4g06a(8AtF11)s02rz{@&}1r#v$b&ttmPaUNzR~w<sW1i{>2oA78#b%4A~*OLrqq9SvPnO%>iqngG+%PT9^)Jp@r@+NmeHHbxc#gqJ4gs5%!tAq((s5Am_B(Napo!Gxwm(&*;9?ELuysYpr0H$UW3@f}Kn#-vr8En~7von*NvWr8s+V%qBx4Rou0yuVPGNoQ-knw4(+}#fs{>+o*BHUjbS;muwBU@Hgzqw?-XTwCBAf!&`O+OBgydPG)+y(IV4y#}PSoBBQrbUeqsIeblf59!2qv{+1{qJ@}Z70^}eXPLb5JL4%y(Mp3ew?di!?dCP_l+0irj3Uo&`&if1Fd^UQPYs&W_?dKbBj8w;y&%gF=RGoKIC9CswIp}2b>dRCG&DEu$x4pV7o%jbXGb8l"""
raw = zlib.decompress(base64.b85decode(packet))
assert len(raw) == 145*6

def unpack(m,t):
    A = np.zeros((t,t),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(t),2)):
        A[i,j] = A[j,i] = m >> k & 1
    return A

def saturated(A):
    for i,j in combinations(range(len(A)),2):
        if not A[i,j]:
            common = np.flatnonzero(A[i]*A[j])
            if not any(A[a,b] and A[a,c] and A[b,c]
                       for a,b,c in combinations(common,3)):
                return False
    return True

def pack(A):
    return sum(int(A[i,j])<<k for k,(i,j) in enumerate(combinations(range(len(A)),2)))

maxima = []
for k in range(145):
    A = unpack(int.from_bytes(raw[6*k:6*k+6],"little"),9 if k==0 else 10)
    if saturated(A):
        maxima.append(A)

# Adding a K5-free edge cannot destroy either coloring obstruction. Thus
# every census graph is a spanning subgraph of a maximum-by-inclusion member.
print("saturated envelopes",[(len(A),hex(pack(A)),len(np.unique(A,axis=0)))
                             for A in maxima],flush=True)

C = 64
def spectral(A,w):
    u = np.sqrt(w)
    e,V = np.linalg.eigh(A*u[:,None]*u)
    H = np.rint(C*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
    G = H@H.T
    # Worst squared entry over all spanning subgraphs, without assuming
    # that positive spectral energy itself is edge-monotone.
    Q = 9*C**4-16*np.maximum(G**2,(C*C*A+G)**2)
    assert np.abs(Q).max() < 2**31
    return Q

def corewitness(A,w):
    t = len(A)
    K = max((x for x in combinations(range(t),4)
             if all(A[i,j] for i,j in combinations(x,2))),key=lambda x:sum(w[list(x)]))
    colors = np.full(t,-1,dtype=int)
    colors[list(K)] = np.arange(4)
    for v in np.argsort(-w):
        if colors[v] == -1:
            cs = [j for j in range(4) if not A[v,K[j]]]
            colors[v] = min(cs,key=lambda j:w[(colors==j)&(A[v]!=0)].sum())
    g = 4*(colors[:,None]==colors)-1
    return 9-np.maximum(g*g,(4*A+g)**2)

def run(A,cap,time_limit):
    t = len(A)
    # Normalize the minimum weight to >=1 and the maximum to <=cap.
    # Cartesian boxes cover real weights; no lattice restriction is used.
    corners = ((np.arange(1<<t)[:,None]>>np.arange(t))&1).astype(np.int64)
    stats = Counter()
    pending = [(np.ones(t,dtype=np.int64),np.full(t,cap,dtype=np.int64))]
    pool = [45-64*A, spectral(A,np.ones(t))]
    clock = time.monotonic()
    hardest = None
    while pending and time.monotonic()-clock < time_limit:
        l,r = pending.pop()
        W = l+corners*(r-l)
        # For a positive diagonal coefficient use the tangent at z in
        # place of w_i²; then the lower bound is separately concave,
        # so its minimum over the entire box occurs at a corner.
        def test(Q):
            diag = np.maximum(0,Q.diagonal())
            val = ((W@Q)*W).sum(axis=1)
            best_gap = None
            for z in ((l+r)//2,np.rint(2*l*r/(l+r)).astype(np.int64)):
                gap = val - ((W-z)**2)@diag
                j = int(np.argmin(gap))
                if gap[j] >= 0:
                    return True,int(gap[j]),j
                if best_gap is None or gap[j]>best_gap[0]:
                    best_gap = int(gap[j]),j
            return False,*best_gap

        stats["boxes"] += 1
        passed = False
        for Q in reversed(pool):
            ok,_,j = test(Q)
            if ok:
                passed = True
                stats["reuse"] += 1
                break
        if passed:
            continue
        proposals = [np.sqrt(l*r), W[j]]
        for w in proposals:
            for build in (spectral,corewitness):
                Q = build(A,w)
                ok,_,_ = test(Q)
                if ok:
                    pool.append(Q)
                    passed = True
                    stats[build.__name__] += 1
                    break
            if passed:
                break
        if passed:
            continue
        # Split the widest multiplicative interval. Width-one intervals with
        # distinct integer endpoints can be split by rescaling the whole box.
        i = int(np.argmax(r/l))
        if r[i]-l[i] <= 1:
            assert max(r)<64
            l,r = 2*l,2*r
        mid = max(l[i]+1,min(r[i]-1,int(np.rint(np.sqrt(l[i]*r[i])))))
        lr,rl = r.copy(),l.copy()
        lr[i] = rl[i] = mid
        pending.extend(((rl,r),(l,lr)))
        hardest = (l.tolist(),r.tolist())
    return not pending,len(pending),dict(stats),hardest

start = time.monotonic()
for cap in (2,4,8,16,32):
    passed = []
    counts = Counter()
    misses = []
    for A in maxima:
        remaining = 255-(time.monotonic()-start)
        if remaining < 1:
            break
        ok,left,stats,box = run(A,cap,min(8,remaining))
        counts.update(stats)
        if ok:
            passed.append(hex(pack(A)))
        else:
            misses.append((hex(pack(A)),left))
    print("independent weight ratio cap",cap,"all-subgraph envelopes certified",
          len(passed),"/",len(maxima),"box counts",dict(counts),
          "unfinished",misses,"certified mask list if partial",
          passed if len(passed)!=len(maxima) else "all",flush=True)
    if time.monotonic()-start>=254 or (misses and not passed):
        break
```
