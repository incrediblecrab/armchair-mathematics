```python
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import combinations
from math import gcd
import subprocess, time

p = 41
work = next((f.parent for f in Path.cwd().glob("axis41-*/cap.cpp")
             if (f.parent/"cap").is_file()), None)
print("previous catalog accessible:", work is not None, flush=True)

P = {
 3:[(2,2,4,4,6,6,8)],
 4:[(1,2,3,5,5,7),(1,4,4,4,5,8)],
 5:[(1,5,5,5,5),(4,4,4,4,8)],
 6:[(1,2,2,6),(5,5,5,5)],
 7:[(1,1,7),(2,2,6)],
 8:[(1,8)],
 9:[(8,8)],
 10:[(1,)]}

def pareto(S):
    return [s for s in sorted(S) if not any(t!=s and all(x<=y for x,y in zip(s,t))
                                             for t in S)]

def budgets(r,left,lo):
    if not r:
        yield ()
    else:
        for d in range(lo,left//r+1):
            for tail in budgets(r-1,left-d,d):
                yield (d,)+tail

@lru_cache(None)
def ext(E,w,F):
    return max(min(h*w,E-h*(F-1)) for h in range(E+1))

def enough(D,C,k):
    if min(C)<1 or sum(C)<41-k: return False
    y=sorted((c+d for c,d in zip(C,D)),reverse=True)
    s=min(y[1],(40+k)//2)
    return min(y[0],40+k-s)+sum(min(s,x) for x in y[1:])>=41-k+sum(D)

def prelim(k,D,sig):
    E,r=40-sum(D),len(D)
    W=[min(k,d-k+1) for d in D]
    C=[min(40-d-k,(k-1)*d,E+(r-2)*w,
           sig[d-k] if d-k<len(sig) else 41) for w,d in zip(W,D)]
    if not enough(D,C,k): return False
    for j in range(r):
        if j and D[j]==D[j-1]: continue
        for F in range(1,min(W[j],C[j])+1):
            U=[]
            for i in range(r):
                w=min(W[i],F)
                v=(r-2)*w+E if i==j else (
                    sum(min(w,D[l]-F+1) for l in range(r) if l!=i and l!=j)
                    +ext(E,w,F))
                U.append(min(C[i],v))
            if enough(D,U,k): return True
    return False

def survivors(k,S):
    return [D for r in range(3,40//k+1) for D in budgets(r,40,k)
            if any(prelim(k,D,s) for s in S)]

active={}
for k in range(3,11):
    active[k]=survivors(k,P[k])
    print("initial common-axis survivors",k,sorted(Counter(map(len,active[k])).items()),
          flush=True)

if work:
    end=time.monotonic()+210
    for d,ks in [(10,[3,4,5,6,7,8]),(11,[5,6,7,8,4,3]),(12,[6,7,8,5,4,3])]:
        for k in ks:
            if not any(d in D or any(v>d for v in D) for D in active[k]): continue
            if end-time.monotonic()<2: break
            dest=work/f"k{k}d{d}.txt"
            t=time.monotonic()
            try:
                run=subprocess.run([str(work/"cap"),str(k),str(d),str(dest)],
                                   check=True,capture_output=True,text=True,
                                   timeout=min(32,end-t))
            except subprocess.TimeoutExpired:
                print("not used: partial catalog",k,d,flush=True)
                continue
            hist=Counter(tuple(map(int,line.split("|",1)[0].split()[2:]))
                         for line in dest.open())
            assert sum(hist.values())==int(run.stdout)
            expected={3:7,4:67,5:463,6:2771,7:13737,8:58385}
            assert sum(hist.values())==expected[k]
            P[k]=pareto(hist)
            active[k]=[D for D in active[k] if any(prelim(k,D,s) for s in P[k])]
            print("through d",d,"k",k,"Pareto",P[k],"surviving budgets by r",
                  sorted(Counter(map(len,active[k])).items()),
                  "seconds",round(time.monotonic()-t,2),flush=True)

# Full Kneser layer bound for the actual abstract profiles; stop at one witness
# per budget, never at the first combination of profiles failing the bound.
divs=(1,2,4,5,8,10,20,40)
K=[[min(q*((u+q-1)//q+(v+q-1)//q-1) for q in divs) if u*v else 0
    for v in range(41)] for u in range(41)]

@lru_cache(None)
def profiles(n,width,ht):
    if not n: return ((),)
    if not width or n>width*ht: return ()
    return tuple((a,)+b for a in range((n+width-1)//width,min(ht,n)+1)
                 for b in profiles(n-a,width-1,a))

@lru_cache(maxsize=180000)
def charge(r,U,V):
    out=[0]*(len(U)+len(V)-1)
    for i,u in enumerate(U):
        for j,v in enumerate(V):
            out[i+j]=max(out[i+j],K[u][v]-(r-2))
    for j in range(len(out)-2,-1,-1): out[j]=max(out[j],out[j+1])
    return tuple(out)

def layers(k,D,sig):
    E,r=40-sum(D),len(D)
    W=[min(k,d-k+1) for d in D]
    C=[min(40-k-d,(k-1)*d,E+(r-2)*w,
           sig[d-k] if d-k<len(sig) else 41) for w,d in zip(W,D)]
    if not enough(D,C,k): return None
    # This is an existence screen, so choosing the tightest sections first is safe.
    ix=sorted(range(r),key=lambda i:(C[i],D[i]))
    D=tuple(D[i] for i in ix); W=[W[i] for i in ix]; C=[C[i] for i in ix]
    def walk(i,left,old,ns,e):
        if i==r: return tuple(old) if left==0 else None
        hi=min(C[i],left-(r-i-1))
        if i and D[i]==D[i-1]: hi=min(hi,ns[-1])
        for h in range(i):
            hi=min(hi,40+k-D[i]-D[h]-ns[h])
        lo=max(1,left-sum(C[i+1:]))
        for n in range(hi,lo-1,-1):
            future=[min(C[j],40+k-D[i]-D[j]-n,
                        *( [40+k-D[h]-D[j]-ns[h] for h in range(i)] or [41]))
                    for j in range(i+1,r)]
            if min(future,default=1)<1 or sum(future)<left-n: continue
            for u in profiles(n,W[i],min(40,E+r-2)):
                if i and D[i]==D[i-1] and n==ns[-1] and u>old[-1]: continue
                b=list(e)
                for v in old:
                    c=charge(r,u,v)
                    for h,z in enumerate(c): b[h]=max(b[h],z)
                    if sum(b)>E: break
                else:
                    ans=walk(i+1,left-n,old+[u],ns+[n],b)
                    if ans is not None: return ans
        return None
    return walk(0,41-k,[],[],[0]*(2*k-1))

stop=time.monotonic()+max(8, min(55, 272-(210-max(0,end-time.monotonic())))) if work else time.monotonic()+225
for k in reversed(range(3,11)):
    good=[]; done=0
    for D in sorted(active[k],key=lambda x:(-len(x),x)):
        if time.monotonic()>stop: break
        for sig in P[k]:
            if prelim(k,D,sig):
                W=layers(k,D,sig)
                if W is not None:
                    good.append((D,W)); break
        done+=1
    print("Kneser layer k",k,"finished",done,"of",len(active[k]),"survived",len(good),
          "examples",good[:2],flush=True)
    if time.monotonic()>stop: break
```
