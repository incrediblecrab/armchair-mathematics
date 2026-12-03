```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

def diagnose(n):
    P = list(permutations(range(1, n+1)))
    rank = {p:i for i,p in enumerate(P)}
    m = 1 << n
    N = m * len(P)
    ids = np.arange(N, dtype=np.int32)
    b = np.arange(m, dtype=np.int32)
    A = (np.array(P)[:, None, :] * (1-2*((b[:, None] >> np.arange(n)) & 1))).reshape(N,n).astype(np.int8)
    neg = (A < 0).sum(axis=1)
    pairs = list(combinations(range(n),2))
    R = np.empty((N,n*n), np.int32)
    ld = np.zeros(N, np.int16)
    dd = (A[:,0] + A[:,1] < 0).astype(np.int16)
    db = (A[:,0] < 0).astype(np.int16)
    sd = [None]*n
    for i in range(n):
        R[:,i] = ids ^ (1 << i)
        if i:
            descent = (A[:,i-1] > A[:,i]).astype(np.int16) << i
            dd |= descent
            db |= descent
    for h,(i,j) in enumerate(pairs):
        ld += (A[:,i] > A[:,j]).astype(np.int16)
        ld += (-A[:,i] > A[:,j]).astype(np.int16)
        pr = np.array([rank[tuple(p[j] if a==i else p[i] if a==j else p[a] for a in range(n))] for p in P])
        f = (1<<i) | (1<<j)
        k = n+2*h
        R[:,k] = (m*pr[:,None] + (b ^ ((((b>>i)^(b>>j))&1)*f))).ravel()
        R[:,k+1] = R[:,k] ^ f
        if j==i+1:
            sd[j] = k
        if (i,j)==(0,1):
            sd[0] = k+1
    lb = ld+neg
    if n==5:
        tops = np.flatnonzero(neg%2==0)
    else:
        tops = set()
        for word in permutations(sd):
            c=0
            for s in word:
                c = R[c,s]
            tops.add(int(c)^(m-1))
        tops = sorted(tops)
    # B rank criterion from the symmetric embedding into S_{2n}.
    suff = np.concatenate([np.sort(A[:,i:],axis=1) for i in range(n)],axis=1)
    counts, subcounts, slice_counts, samples = Counter(), Counter(), Counter(), {}
    def win(v):
        return tuple(map(int,A[v]))
    for w in tops:
        IB = (suff >= suff[w]).all(axis=1)
        # Independently generate the intrinsic D ideal down all Bruhat covers.
        ID = np.zeros(N,bool)
        ID[w] = True
        v = np.array([w])
        for k in range(int(ld[w])-1,-1,-1):
            u = R[v,n:]
            v = np.unique(u[ld[u]==k])
            ID[v] = True
        assert np.all(IB[ID]) and not np.any(neg[ID]%2)
        q = np.full(N,-1,np.int16)
        q[IB] = IB[R[IB]].sum(axis=1) - lb[w]
        assert q[IB].min()==0
        X = np.flatnonzero(q==0)
        E = R[X]
        H = db[X] & db[w]
        raw = (q[E]>0) & (lb[E]>lb[X,None])
        hit = raw & ((db[E]&H[:,None])==H[:,None])
        strata = np.where(ID[X],2,np.where(neg[X]%2,0,1))
        # Pattern = 1 if short exists, plus 2 if long exists.
        short = hit[:,:n].any(axis=1)
        long = hit[:,n:].any(axis=1)
        rawshort = raw[:,:n].any(axis=1)
        for tag,M in (("unrestricted",raw),("max_common_JB",hit)):
            patt = M[:,:n].any(axis=1).astype(int) + 2*M[:,n:].any(axis=1)
            freq = np.bincount(4*strata+patt,minlength=12).reshape(3,4)
            for s,p in np.ndindex(3,4):
                counts[tag,s,p] += int(freq[s,p])
        # Exact audit over smaller JB. If any long is eligible for H,
        # it stays eligible for every subset of H.
        for r in np.flatnonzero(rawshort & ~long):
            x = X[r]
            h = int(H[r])
            j = h
            good = []
            while True:
                keep = raw[r] & ((db[E[r]] & j)==j)
                if keep[:n].any() and not keep[n:].any():
                    good.append(j)
                if not j: break
                j=(j-1)&h
            if good:
                s=int(strata[r])
                subcounts[s,"pairs"] += 1
                subcounts[s,"triples"] += len(good)
                if s==2 and h not in good and ("smaller_only",s) not in samples:
                    samples["smaller_only",s] = dict(w=win(w),x=win(x),JB=good)
        # Among surviving D-comparable pairs with eligible short edges,
        # does an eligible positive long reflection use the same position?
        for i in range(n):
            sel = (strata==2) & hit[:,i]
            if sel.any():
                cols = [n+2*h+o for h,pair in enumerate(pairs) if i in pair for o in (0,1)]
                local = hit[sel][:,cols].any(axis=1)
                slice_counts["short_edges"] += int(sel.sum())
                slice_counts["with_same_position_long"] += int(local.sum())
        for s,mask in ((0,(strata==0)&short&~long),
                       (1,(strata==1)&short&~long),
                       (2,(strata==2)&short)):
            rows = np.flatnonzero(mask)
            if not len(rows): continue
            r = rows[np.argmin(lb[X[rows]])]
            x = X[r]
            score=(int(lb[w]),int(lb[x]),int(w),int(x))
            if s not in samples or score < samples[s][0]:
                pos = [(("flip",k+1) if k<n else
                        ("swap" if (k-n)%2==0 else "negative_swap",
                         *(i+1 for i in pairs[(k-n)//2])),
                        win(E[r,k]),int(q[E[r,k]]+lb[w]))
                       for k in np.flatnonzero(hit[r])]
                samples[s]=(score,dict(w=win(w),x=win(x),lB=int(lb[w]),lD=int(ld[w]),
                                       JB=[i for i in range(n) if int(H[r])>>i&1],
                                       sizes=(int(IB.sum()),int(ID.sum())),B_detectors=pos))
    print("rank",n,"tops",len(tops),"columns: neither, short only, long only, both")
    for s,name in enumerate(("odd control","even B-comparable but not D-comparable","D-comparable")):
        print(name,{tag:[counts[tag,s,p] for p in range(4)] for tag in ("unrestricted","max_common_JB")},
              "some admissible JB short-only: pairs,triples",(subcounts[s,"pairs"],subcounts[s,"triples"]))
    print("D-comparable local co-detectors",dict(slice_counts),"samples",samples,flush=True)
    assert sum(counts["max_common_JB",2,p] for p in range(4)) == {5:327136,6:97200}[n]

diagnose(5)
diagnose(6)
```
