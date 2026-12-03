```python
from math import comb
from fractions import Fraction
import numpy as np

def audit(m,d,rs,a,c):
    P = [(j,p,m-r+p,r-2*p) for j,r in enumerate(rs)
         for p in range(max(0,r-m),r//2+1)
         if (p>=c if j<2 else a<=p<c if j==2 else p<a)]
    N = sum(comb(m,p)*comb(m-p,e)*(1<<s) for _,p,e,s in P)
    def missing(k,h,profiles):
        u,w = k-2*h,m-k+h
        for f in range(h+1):
            for z in range(h-f+1):
                q = h-f-z
                intervals = sorted((max(0,p-f-w), min(u,u+w-e+z))
                                   for _,p,e,s in profiles if p>=f and e>=z and s>=q)
                last = -1
                for l,r in intervals:
                    if l>last+1: break
                    last = max(last,r)
                if last<u: return (f,z,last+1)
        return None
    um = [(h,missing(d+1,h,P)) for h in range((d+1)//2+1)]
    shattered = [h for h,miss in um if miss is None]
    if shattered: return N,("unmarked shattered h",shattered)
    marked_reject = []
    for t in range(a,c+1):
        split = [[],[]]
        for x in P:
            j,p,e,s = x
            split[int(j in (0,3) or (j==2 and p>=t))].append(x)
        cert = []
        for h in range(d//2+1):
            for b in (0,1):
                miss = missing(d,h,split[b])
                if miss is not None:
                    cert.append((h,b,miss))
                    break
            else:
                marked_reject.append((t,h))
                break
        else:
            return N,("WIN",t,um,cert)
    return N,("marked rejected (t,h)",marked_reject)

def run(m):
    # Optimize over every five-rank tuple, including tuples with empty slices.
    # An unmarked transversal probe of k=d+1 coordinates must miss SOME
    # number x of ones. For one rank in a p-interval, only its least feasible
    # p matters here: the allowable x-interval shrinks as p and e increase.
    end,R = m+1,2*m+1
    I,J = np.triu_indices(end+1)
    dtype = np.int64 if m<=32 else object
    pref = np.zeros((end+1,R),dtype=dtype)
    V = np.full((end,R),-1,dtype=np.int16)
    for r in range(R):
        for p in range(max(0,r-m),r//2+1):
            e,s = m-r+p,r-2*p
            pref[p+1,r] = comb(m,p)*comb(m-p,e)*(1<<s)
            V[p,r] = m-max(p,e)+min(p,e,s)
    pref = pref.cumsum(axis=0)
    mx = np.full((end+1,end+1,R),-1,dtype=np.int16)
    for lo in range(end):
        mx[lo,lo+1:] = np.maximum.accumulate(V[lo:],axis=0)
    ranks = np.arange(R)
    intervals = [(J,np.full_like(J,end)),(I,J),(np.zeros_like(I),I)]
    W,VV,L,E = [],[],[],[]
    for lo,hi in intervals:
        W.append(pref[hi]-pref[lo])
        VV.append(mx[lo,hi])
        lp = np.maximum(lo[:,None],np.maximum(0,ranks-m))
        exists = (lp<hi[:,None]) & (2*lp<=ranks)
        L.append(np.where(exists,lp,3*m))
        E.append(m-ranks+lp)
    order = [0,0,1,2,2]
    def dp(legal):
        cur = np.where(legal[0],W[0],-1)
        for j in order[1:]:
            prev = np.maximum.accumulate(cur,axis=1)[:,:-1]
            cur = np.full_like(cur,-1)
            cur[:,1:] = np.where((prev>=0)&legal[j][:,1:],prev+W[j][:,1:],-1)
        return cur

    counts = [0,0]
    best = [None,None]
    for d in range(4,m):
        k,bound = d+1,comb(2*m+1,d)
        maxval = [-1,-1]
        for x in range(k+1):
            # Realization for a transversal: p <= m-k+x and e <= m-x.
            legal = [(vv<=d)&((lp>m-k+x)|(ep>m-x))
                     for vv,lp,ep in zip(VV,L,E)]
            for full in (0,1):
                ls = ([z&(w>0) for z,w in zip(legal,W)] if full else legal)
                cur = dp(ls)
                idx = int(cur.argmax())
                row,r = divmod(idx,R)
                val = int(cur[row,r])
                maxval[full] = max(maxval[full],val)
                if val<0: continue
                ratio = Fraction(val,bound)
                if best[full] is not None and ratio<=best[full][0]: continue
                paths = {i:(int(W[0][row,i]),(i,)) for i in range(R) if ls[0][row,i]}
                for j in order[1:]:
                    nxt,last = {},None
                    for i in range(R):
                        if ls[j][row,i] and last is not None:
                            nxt[i] = (last[0]+int(W[j][row,i]),last[1]+(i,))
                        if i in paths and (last is None or paths[i]>last):
                            last = paths[i]
                    paths = nxt
                assert paths[r][0]==val
                best[full] = (ratio,(d,paths[r][1],int(I[row]),int(J[row]),x,val,bound))
        for full in (0,1):
            counts[full] += int(maxval[full]>bound)
        assert maxval[0]>=bound
    print("m",m,"#d with strict excess (all, five nonempty)",counts,flush=True)
    for label,B in zip(("all","five"),best):
        if B is None: continue
        ratio,(d,rs,a,c,x,N,bound) = B
        if label=="all" and ratio==1: continue
        val,outcome = audit(m,d,rs,a,c)
        assert N==val
        print(label,"best ratio, (d,ranks,a,b,missing transversal x,N,bound), audit:",
              str(ratio),(d,rs,a,c-1,x,N,bound),outcome,flush=True)
        if ratio>1 and outcome[0]=="WIN": return True
    return False

for m in [*range(13,33),36,40,48]:
    if run(m): break
```
