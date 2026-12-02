```python
from collections import Counter
import numpy as np

# E8: 1-2-3-4-5-6-7, with 8 attached to 3. Arrays are zero-based.
n = 8
adj = [[1], [0,2], [1,3,7], [2,4], [3,5], [4,6], [5], [2]]
A = 2*np.eye(n, dtype=np.int32)
for k in range(n):
    A[k, adj[k]] = -1
i, j = 0, 6
lam = tuple(int(k in (i,j)) for k in range(n))

# Orbit of omega_1+omega_7. A shortest path gives the actual coset minimum.
states = [lam]
idx = {lam:0}
parent, letter, length, support = [-1], [-1], [0], [0]
rho = [(1,)*n]
rows = []
def simple(a,k):
    b = list(a)
    c = a[k]
    b[k] = -c
    for t in adj[k]:
        b[t] += c
    return tuple(b)

for g,a in enumerate(states):
    row = []
    for k in range(n):
        b = simple(a,k) if a[k] else a
        h = idx.get(b)
        if h is None:
            h = idx[b] = len(states)
            states.append(b)
            parent.append(g)
            letter.append(k)
            length.append(length[g]+1)
            support.append(support[g] | (1 << k))
            rho.append(simple(rho[g],k))
        row.append(h)
    rows.append(row)
N = len(states)
assert N == 30240
S = np.array(rows,dtype=np.int32).T.copy()
D = np.array(length,dtype=np.int32)
P = np.array(rho,dtype=np.int32)  # g*rho, a regular weight identifying g itself
mask = np.array(support)
has_i, has_j = (mask & (1<<i)) != 0, (mask & (1<<j)) != 0
valid = has_i & has_j

# Positive roots, in simple-root coordinates, and their actions on the orbit.
roots, perm, rootset = [], [], set()
for k in range(n):
    b = tuple(int(t==k) for t in range(n))
    roots.append(b)
    rootset.add(b)
    perm.append(S[k])
for r,b in enumerate(roots):
    c = A @ b
    for k in range(n):
        if c[k] < 0:
            t = list(b)
            t[k] -= int(c[k])
            t = tuple(t)
            if t not in rootset:
                rootset.add(t)
                roots.append(t)
                perm.append(S[k,perm[r][S[k]]])
assert len(roots) == 120
L = 118
degree = np.zeros(N,dtype=np.int32)
down = np.full((N,120),-1,dtype=np.int32)
fi = np.full(N,-1,dtype=np.int32)
fj = fi.copy()
for r,(b,p) in enumerate(zip(roots,perm)):
    # In the FULL group s_b*g >= v iff its coset's support has both tips.
    degree += valid[p]
    for F,present in ((fi,has_i),(fj,has_j)):
        lost = valid & ~present[p]
        assert np.all(F[lost] == -1)
        F[lost] = r
    # Test the actual endpoint on a regular weight, not just its coset.
    b = np.array(b,dtype=np.int32)
    actual = np.all(P - (P@b)[:,None]*(A@b) == P[p],axis=1)
    keep = valid & valid[p] & actual & (D[p] < D)
    down[keep,r] = p[keep]

q = degree-L
coinc = valid & (fi>=0) & (fi==fj)
assert np.all(q[valid] == (2-(fi>=0).astype(int)-(fj>=0).astype(int)+coinc)[valid])
# Classify positive vertices: coincidence, F_1 empty, F_7 empty, both empty.
kind = np.zeros(N,dtype=np.uint8)
kind[coinc] = 1
kind[valid & (fi<0) & (fj>=0)] = 2
kind[valid & (fi>=0) & (fj<0)] = 4
kind[valid & (fi<0) & (fj<0)] = 8

# Parabolic Bruhat order on minima is graded by full length. Propagate
# witnesses along its actual length-one reflection edges, not weak order.
flags = kind.copy()
cw = np.where(coinc,np.arange(N),-1)
pw = np.where(valid & (q>0),np.arange(N),-1)
seeds = []
for g in np.flatnonzero(valid):
    hs = down[g,down[g]>=0]
    cs = hs[D[hs]==D[g]-1]
    if len(cs):
        flags[g] |= np.bitwise_or.reduce(flags[cs])
        for W in (cw,pw):
            if W[g]<0:
                choices = W[cs]
                choices = choices[choices>=0]
                if len(choices):
                    W[g] = choices.min()
    if kind[g] and not np.any(pw[cs]>=0):
        seeds.append(int(g))

critical = list(map(int,np.flatnonzero(valid & (q==0) & (pw>=0))))
fail = []
detcount, minjump, eligible, cdet = {}, {}, {}, {}
for g in critical:
    hs = down[g,down[g]>=0]
    pos = hs[q[hs]>0]
    eligible[g],detcount[g],cdet[g] = len(hs),len(pos),int(coinc[pos].sum())
    if not len(pos):
        fail.append(g)
    else:
        minjump[g] = int((D[g]-D[pos]).min())

def hist(values):
    return dict(sorted(Counter(map(int,values)).items()))
print("cosets, valid, length(w):", N,int(valid.sum()),L)
print("full degrees on valid:",hist(degree[valid]))
print("positive types (1=coinc,2=empty1,4=empty7,8=both empty):",hist(kind[kind!=0]))
print("minimal positive seeds:",len(seeds))
print("zero, critical, witness-free, failure:",int((valid&(q==0)).sum()),len(critical),
      int((valid&(q==0)).sum())-len(critical),len(fail))
print("critical by OR of witness types:",hist(flags[critical]))
print("critical by number of actual detectors:",hist(detcount.values()))
print("critical by shortest detector jump:",hist(minjump.values()))
withcoin = [g for g in critical if cw[g]>=0]
print("coincident-witness starts, with no direct coincident detector, with no direct detector:",
      len(withcoin),sum(cdet[g]==0 for g in withcoin),sum(detcount[g]==0 for g in withcoin))

def word(g):
    out = []
    while g:
        out.append(letter[g])
        g = parent[g]
    return out
def digits(ww):
    return ''.join(str(k+1) for k in ww) or 'e'
def longest_times_word(g):
    a = tuple(map(int,-P[g]))  # Omega=-1 in E8
    out = []
    while min(a)<0:
        k = next(k for k in range(n) if a[k]<0)
        out.append(k)
        a = simple(a,k)
    assert a==(1,)*n and len(out)==120-length[g]
    return digits(out)
def below(h,g):
    for k in word(g):
        u = S[k,h]
        if D[u]<D[h]:
            h = u
    return h==0
def label(r):
    return roots[r] if r>=0 else None

# Independent greedy subword check of the witness search. Every positive
# vertex lies above a seed by the cover propagation, so testing all seeds
# also detects any comparability the propagation might have missed.
G = np.flatnonzero(valid)
words = [word(int(g)) for g in G]
for_col = np.full((max(map(len,words)),len(G)),8,dtype=np.int8)
for a,ww in enumerate(words):
    for_col[:len(ww),a] = ww
trans = np.vstack((S,np.arange(N,dtype=np.int32)))
greedy = np.zeros(len(G),dtype=bool)
for seed in seeds:
    residual = np.full(len(G),seed,dtype=np.int32)
    for ks in for_col:
        h = trans[ks,residual]
        residual = np.where(D[h]<D[residual],h,residual)
    greedy |= residual==0
assert np.array_equal(greedy,pw[G]>=0)
print("independent subword check agrees on",len(G),"vertices")

if critical:
    pool = fail if fail else critical
    g = min(pool,key=lambda g:(cw[g]<0,flags[g]!=1,cdet[g]!=0,
                               detcount[g],-minjump.get(g,0),eligible[g],D[g],g))
    h = int(cw[g] if cw[g]>=0 else pw[g])
    v = idx[simple(simple(lam,j),i)]
    assert below(v,h) and below(h,g)
    print("FAILURE" if fail else "DETECTED EXAMPLE",
          "(elements displayed as Omega times the following reduced words)")
    for name,u in (("x",g),("w",v),("witness",h)):
        print(name,digits(word(u)),"length",120-length[u],"degree",int(degree[u]),
              "F1,F7",label(fi[u]),label(fj[u]))
        if fail:
            print("full reduced word:",longest_times_word(u))
    print("ALL eligible endpoints: root; word after Omega; length; degree; defect")
    for r in np.flatnonzero(down[g]>=0):
        u = int(down[g,r])
        print(roots[r],digits(word(u)),120-length[u],int(degree[u]),int(q[u]))
```
