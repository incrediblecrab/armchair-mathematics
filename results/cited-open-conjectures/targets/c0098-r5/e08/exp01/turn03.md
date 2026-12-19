```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod
import base64, hashlib, json, zlib

def pack(x):
    return base64.b85encode(zlib.compress(json.dumps(x,separators=(",",":")).encode(),9)).decode()

@cache
def parts(n,h):
    if not n:
        return ((),)
    return tuple((v,)+s for v in range(min(n,h),0,-1) for s in parts(n-v,v))

def populations(n,q,lo=1):
    if q==1:
        if n>=lo:
            yield (n,)
    else:
        for x in range(lo,n//q+1):
            for tail in populations(n-x,q-1,x):
                yield (x,)+tail

def assignments(p):
    raw=0
    profiles=0
    result=[]
    for m in range(3,(p-1)//3+1):
        for q in range(3,(p-1)//m+1):
            @cache
            def opts(a):
                ans=[]
                for r in parts(a,m):
                    k=max(m+r[0]-1,(m+a+2)//2)
                    if k<=p-1-m-a:
                        ans.append((r,k,len(r),sum(r[q-2:])))
                return ans
            for aa in populations(p-m,q):
                raw+=prod(comb(len(parts(a,m))+j-1,j) for a,j in Counter(aa).items())
                options=[opts(a) for a in aa]
                if not all(options):
                    continue
                budget=[0]*(q+1)
                lengths=[0]*(q+1)
                for i in reversed(range(q)):
                    budget[i]=budget[i+1]+min(e[1] for e in options[i])
                    lengths[i]=lengths[i+1]+min(e[2] for e in options[i])
                def walk(i,start,used,n,star,rr,kk):
                    nonlocal profiles
                    if used+budget[i]+max(star,(n+lengths[i]+4)//2-q)>p:
                        return
                    if i<q:
                        for j in range(start,len(options[i])):
                            r,k,l,s=options[i][j]
                            walk(i+1,j if i+1<q and aa[i]==aa[i+1] else 0,
                                 used+k,n+l,max(star,s),rr+(r,),kk+(k,))
                        return
                    out=[]
                    def merge(seq):
                        for h,w in enumerate(seq):
                            if h==len(out):
                                out.append(w)
                            elif w>out[h]:
                                out[h]=w
                    for j,r in enumerate(rr):
                        if len(r)>q-2:
                            b=max(s[0] for h,s in enumerate(rr) if h!=j)
                            merge(b+w-1 for w in r[q-2:])
                    if used+sum(out)>p:
                        return
                    for t in range(1,m+1):
                        if sum(r[0]>=t for r in rr)<2:
                            break
                        nt=1+sum(sum(w>=t for w in r) for r in rr)
                        merge([2*t-1]*max(0,(nt+4)//2-q))
                    slack=p-used-sum(out)
                    if slack<0:
                        return
                    profiles+=1
                    def allot(j,left,c):
                        if j==q:
                            result.append((m,rr,c,tuple(out)))
                            return
                        lo=max(kk[j],c[-1]) if j and rr[j]==rr[j-1] else kk[j]
                        hi=min(kk[j]+left,p-1-m-aa[j])
                        for k in range(lo,hi+1):
                            allot(j+1,left-(k-kk[j]),c+(k,))
                    allot(0,slack,())
                walk(0,0,1,1,0,(),())
            opts.cache_clear()
    return raw,profiles,sorted(result)

@cache
def axes(p):
    def canonical(T):
        return min(tuple(sorted((z-x)*pow((y-x)%p,-1,p)%p for z in T))
                   for x in T for y in T if x!=y)
    return tuple(sorted({canonical((0,1,z)) for z in range(2,p)}))

@cache
def marked(p,b):
    return tuple(B for tail in combinations(range(1,p),b-1)
                 for B in [(0,)+tail]
                 if B==min(tuple(sorted((v-u)%p for v in B)) for u in B))

@cache
def tight_tables(p,A,b):
    k=len(A)+b-1
    rows=[]
    for B in marked(p,b):
        C=tuple(sorted({(v-u)%p for u in A for v in B}))
        if len(C)>k:
            continue
        assert len(C)==k
        axis,both={},{}
        for t in range(2,p):
            J=set.intersection(*[{(a+t*c)%p for c in C} for a in A])
            I=J.intersection(*[{(v+(t-1)*c)%p for c in C} for v in B])
            if J:
                axis[t]=tuple(sorted(J))
            if I:
                both[t]=tuple(sorted(I))
        rows.append((B,C,axis,both))
    return rows

@cache
def local(p,A,r,stage):
    for row in tight_tables(p,A,r[0]):
        cap=sorted(map(len,row[stage].values()),reverse=True)
        if len(cap)>=len(r)-1 and all(v<=w for v,w in zip(r[1:],cap)):
            return True
    return False

for p in (29,31):
    raw,prof,records=assignments(p)
    assert len(set(records))==len(records)
    print("prime/raw/profiles/assignments",p,raw,prof,len(records),flush=True)
    assert (raw,prof,len(records))==({29:(4605120,56,61),31:(13403194,334,395)}[p])
    counts=Counter()
    witnesshist=Counter()
    remaining=[]
    labels=[]
    for index,(m,rr,c,out) in enumerate(records):
        assert m==3 and 1+sum(c)+sum(out)<=p
        tight=sorted((i for i,(r,k) in enumerate(zip(rr,c))
                      if r[0]>=2 and k==m+r[0]-1),
                     key=lambda i:(rr[i][0],-len(rr[i]),i))
        for stage in (2,3):
            dead=[next((i for i in tight if not local(p,A,rr[i],stage)),None) for A in axes(p)]
            if None not in dead:
                one=next((i for i in tight if all(not local(p,A,rr[i],stage) for A in axes(p))),None)
                labels.append((stage,one if one is not None else dead))
                witnesshist[(stage,rr[one] if one is not None else "mixed")]+=1
                counts[stage]+=1
                break
        else:
            live=[A for A,i in zip(axes(p),dead) if i is None]
            labels.append((0,dead))
            remaining.append((index,rr,c,out,live))
    for A in axes(p):
        for b in (2,3):
            for B,C,J,I in tight_tables(p,A,b):
                print("tight",p,A,B,C,"J capacities",{t:len(v) for t,v in J.items()},"I",I)
    print("axis reps",axes(p),"axis-only / marked rejections",dict(counts),
          "hist",sorted(witnesshist.items(),key=str))
    print("per-assignment witnesses (sorted m,r,c,out; stage 2=axis, 3=both, zero-based ray):",pack(labels))
    print("remaining",len(remaining),"signature multiplicities",
          sorted(Counter((r,k) for _,rr,c,_,_ in remaining for r,k in zip(rr,c)).items()))
    print("remaining records b85/zlib/json:",pack(remaining),flush=True)
```
