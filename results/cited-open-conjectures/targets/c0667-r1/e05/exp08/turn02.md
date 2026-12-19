```python
import sys, pathlib, pickle, collections, time
work = pathlib.Path("/tmp/finite_limb_r5a73uq7")
sys.path.insert(0,str(work))
from limbs import *
extra = r'''
from functools import lru_cache
import sympy as sp

@lru_cache(maxsize=24000)
def rb(a):
    return xbox(pd(a)[0],1,rad(a))

@lru_cache(maxsize=4096)
def rcmp(a,b):
    if a==b: return 0
    A,B=rb(a),rb(b)
    if A[1]<B[0]: return -1
    if B[1]<A[0]: return 1
    x=sp.Symbol("x")
    p,q=pd(a)[0],pd(b)[0]
    f=sp.Poly.from_list(list(p),x,domain=sp.ZZ)
    h=sp.gcd(f,sp.Poly.from_list(list(q),x,domain=sp.ZZ))
    if h.degree():
        ds=ders(tuple(map(int,h.all_coeffs())))
        lo=min(A[0],B[0])**2//S-2
        hi=max(A[1],B[1])**2//S+2
        if above(ds,lo)>above(ds,hi):
            assert above(ders(p),lo)==above(ders(q),lo)==1
            return 0
    raise ArithmeticError(("distinct radii need more precision",a,b))

def graphcode(a):
    adj=[[]]
    def walk(v,t):
        for u in t:
            w=len(adj); adj.append([v]); adj[v].append(w); walk(w,u)
    walk(0,a)
    deg=list(map(len,adj)); rem=len(adj); ends=[i for i,d in enumerate(deg) if d<=1]
    while rem>2:
        rem-=len(ends); nxt=[]
        for i in ends:
            for j in adj[i]:
                deg[j]-=1
                if deg[j]==1: nxt.append(j)
        ends=nxt
    def enc(v,p): return tuple(sorted(enc(j,v) for j in adj[v] if j!=p))
    return min(enc(v,-1) for v in ends)

def limbs_for(n,hA,ai,wi,b,site,t):
    sa,a=HEAD[ai]; sw,w=HEAD[wi]
    A=handle(a,hA-sa)
    W=handle(w,n-hA-b-sw)
    return A,W,tune(W,site,b,t)

def nonzero_factor(a,b):
    x=sp.Symbol('y')
    f=lambda t:sp.Poly.from_list(list(pd(t)[0]),x,domain=sp.ZZ)
    return sp.factor(sp.gcd(f(a),f(b)).as_expr())
'''
(work/"extra.py").write_text("from limbs import *\n"+extra)
from extra import *
with (work/"near35.pkl").open("rb") as f: near=pickle.load(f)
n=35; k,G=reference(n); win=graphcode(comet(n,k))
seeds=sorted(set((h,ai,wi,b,site) for h,ai,wi,b,site,t,_ in near))
eligible=[]; groups={}; matched={}; detuned=[]; labels=collections.Counter()
for s in seeds:
    h,ai,wi,b,site=s
    A,W,_=limbs_for(n,*s,0)
    if above(ders(pd(A)[0]),4*S)==0 or rcmp(A,W)<=0: continue
    eligible.append(s)
    for t in range(b//2+1):
        A,W,J=limbs_for(n,*s,t); key=s+(t,)
        sign=rcmp(A,J); labels["all t"]+=1
        if not sign:
            labels["exact match"]+=1
            matched[key]=nonzero_factor(A,J)
        else:
            X,Y=(rb(A),rb(J)) if sign>0 else (rb(J),rb(A))
            detuned.append((X[0]-Y[1],X[1]-Y[0],key))
        T=join(A,J); code=graphcode(T)
        if code not in groups: groups[code]=(gapbox(T),key)
def show(key):
    h,ai,wi,b,p,t=key
    return (h,HEAD[ai],HEAD[wi],b,p,t)
rank=sorted((g,key) for code,(g,key) in groups.items() if code!=win)
assert all(g[0]>G[1] for g,key in rank)
print("screened seed tuples, eligible seeds, exact t counts:",len(seeds),len(eligible),dict(labels))
print("distinct unrooted joined trees:",len(groups),"winning-comet isomorphism:",win in groups)
for g,key in rank[:3]:
    print("loss g*2^96",g,"ratio*10^6 bounds",g[0]*10**6//G[1],-(-g[1]*10**6//G[0]),"parameters",show(key))
if detuned:
    d0,d1,key=min(detuned)
    print("smallest positive detuning interval in 2^-96:",d0,d1,"params",show(key),"other lower bounds >= its upper or duplicate:",
          all(z[0]>=d1 or z[:2]==(d0,d1) for z in detuned))
print("distinct gcds of finite matches",collections.Counter(map(str,matched.values())))
if matched:
    key=min(matched,key=lambda z:(len(str(matched[z])),z))
    A,W,J=limbs_for(n,*key)
    print("example exact match",show(key),"gcd",matched[key],"r*2^96",rb(A),"joined gap",gapbox(join(A,J)))
with (work/"exact35.pkl").open("wb") as f: pickle.dump((eligible,groups,matched,detuned),f)
```
