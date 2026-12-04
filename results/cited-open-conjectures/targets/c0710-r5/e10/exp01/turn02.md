```python
import os, tempfile, sys
work = tempfile.mkdtemp(prefix="square_split_")
src = r'''
from math import gcd, prod
from functools import lru_cache
from bisect import bisect_left, bisect_right
from itertools import combinations
from collections import defaultdict, Counter

def b(m):
    r=3*m-(1 if m%2==0 else 2)
    return (r*r-1)//24

Z=65536
spf=list(range(Z+1))
for p in range(2,257):
    if spf[p]==p:
        for i in range(p*p,Z+1,p):
            if spf[i]==i: spf[i]=p
pp=[()]*(Z+1)
om=[0]*(Z+1)
groups=defaultdict(list)
for i in range(1,Z+1):
    if i>1:
        p=spf[i]; t=i//p; e=p
        while t%p==0: t//=p; e*=p
        pp[i]=(e,)+pp[t]; om[i]=len(pp[i])
    groups[om[i],i%2].append(i)

@lru_cache(None)
def divs(n):
    ds=[1]
    for v in pp[n]:
        p=spf[v]; last=ds[:]
        while v>1:
            v//=p; last=[x*p for x in last]; ds+=last
    return tuple(sorted(ds))

@lru_cache(None)
def divgroup(n,w,par):
    return tuple(x for x in divs(n) if om[x]==w and x%2==par)

def initial(s,even):
    G=1<<s; d=2 if even else 1
    primes=(3,5,7,11,13,17,19,23)
    L=max(1000001,8*prod(primes[:s-1]) if even else prod(primes[:s]))
    ms=[m for m in range(13,2*G+1) if not any(
        L**(2*j-s)*((m-1)//(1<<j))**(2*s) > d**(2*j)*(b(m)-1)**s
        for j in range((s+1)//2,s+1))]
    return L,ms

def qdata(P,C,c,ms):
    q=c*c*P*C
    vs=[v*2 if c==2 and v%2==0 else v for v in pp[P]+pp[C]]
    ts=[1]
    for v in sorted(vs,reverse=True): ts.append(ts[-1]*v)
    eligible=[]
    for m in ms:
        z=max(t*((m-1)>>j) for j,t in enumerate(ts))
        B=b(m)-1
        if z*z<=q*B:
            eligible.append((m,(q*B-z*z)//(2*z)))
    return tuple(vs),eligible

def scan(s,even,progress=False):
    c=2 if even else 1; G=1<<s; L,ms=initial(s,even)
    if not ms: return
    B=b(max(ms))-1; MM=4*B+2*G
    pcmin=(L+c*c-1)//(c*c)
    shapes=[(k,l,k*l) for k in range(1,G+1) for l in range(1,G//k+1)]
    data={}; seeds=defaultdict(dict); stats=Counter()
    for (k,l,g),(K,I,J) in combinations(shapes,2):
        A=K*K-k*k; D=I*I-l*l
        # Both endpoints of each pair must be integral and, for even q, odd.
        if not even and ((k-l)%2 or (K-I)%2): continue
        def candidates():
            if D==0:
                for C in divs(A):
                    par=(1-C%2) if even else 1
                    if not even and C%2==0: continue
                    lo=(pcmin+C-1)//C; hi=min(C,MM//(A//C))
                    if lo>hi: continue
                    arr=groups[s-om[C],par]
                    for i in range(bisect_left(arr,lo),bisect_right(arr,hi)):
                        yield arr[i],C
            else:
                for P in divs(abs(D)):
                    if not even and P%2==0: continue
                    if gcd(P,l*I)>1: continue
                    par=(1-P%2) if even else 1
                    lo=max(P,(pcmin+P-1)//P)
                    if A:
                        if lo>A: continue
                        arr=divgroup(A,s-om[P],par); hi=A
                    else:
                        hi=MM//(abs(D)//P)
                        if lo>hi: continue
                        arr=groups[s-om[P],par]
                    for i in range(bisect_left(arr,lo),bisect_right(arr,hi)):
                        yield P,arr[i]
        for P,C in candidates():
            if gcd(P,C)!=1: continue
            q=c*c*P*C
            M=(A//C)*P+(D//P)*C
            h4=M-2*(J-g)
            if h4%4: continue
            h=h4//4
            if max(g,h+J)-min(0,h)>B: continue
            u2=abs(k*P-l*C); U2=abs(K*P-I*C)
            if c==2:
                if not (u2&U2&1): continue
                u=u2; U=U2
            else:
                u=u2//2; U=U2//2
            if gcd(u,q)!=1: continue
            assert U*U-u*u==h*q
            stats["pair reconstructions"]+=1
            if q not in data: data[q]=qdata(P,C,c,ms)
            if data[q][1]: seeds[q].setdefault(u*u%q,u)
    stats["q before projection"]=len(data)
    stats["q after projection"]=len(seeds)
    stats["unit square seeds"]=sum(map(len,seeds.values()))
    if progress: print("seed stage",s,even,dict(stats),flush=True)
    for q,res in seeds.items():
        vs,eligible=data[q]; T=prod(vs)
        assert T*c==q
        ones=[0]
        for v in vs:
            t=T//v; e=t*pow(t,-1,v)
            ones=[(r+sign*e)%T for r in ones for sign in (-1,1)]
        for a,u in res.items():
            R=sorted(u*y%T for y in ones)
            # Later translations by T only enlarge the square span.
            n=len(R); roots=R+[x+T for x in R]+[x+2*T for x in R]
            squares=[x*x for x in roots]
            assert squares[0]%q==a
            for m,lim in eligible:
                for i in range(bisect_right(R,lim)):
                    stats["windows"]+=1
                    if squares[i+m-1]-squares[i] < q*b(m):
                        inds=[(x-squares[i])//q for x in squares[i:i+m]]
                        print("WIN",s,q,b(m),squares[i],inds,flush=True)
                        raise RuntimeError("win")
    print("finished",s,"even" if even else "odd",dict(stats),flush=True)
'''
path=os.path.join(work,"splitrun.py")
with open(path,"x") as f: f.write(src)
print("module",path,flush=True)
sys.path.insert(0,work)
from splitrun import scan
for s in (5,6):
    for even in (False,True): scan(s,even,True)
```
