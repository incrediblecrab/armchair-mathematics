```python
import itertools as it, math, time, hashlib
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from pysat.solvers import Solver

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
I=[vi[p] for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(p,k):
    a,b=D[k%6]; return p[0]+a,p[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,s=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in vi for z in (q,r,s)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q)); row=[0]*45
            for z,c in ((p,1),(q,1),(r,-1),(s,-1)): row[vi[z]]=c
            H.append(row)
H=np.array(H,dtype=np.int64); A=H[:,I]; B=np.zeros((42,84),dtype=np.int64)
for j,h in enumerate(I):
    p=V[h]
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
gaps=[[tuple(i for i,e in enumerate(E) if z in e) for z in side[1:-1]] for side in sides]
def lr(a,b,c,cap):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return []
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b); out=[]
    def visit(h):
        if h==len(cells):
            out.append(''.join(str(f[z]+1) for z in cells)); return
        i,j=cells[h]
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v; visit(h+1); used[v]-=1; del f[i,j]
            if len(out)>=cap: return
    visit(0); return out
horn=[]
for r in range(1,8):
    ss=list(it.combinations(range(1,9),r))
    sh=[tuple(x-i-1 for i,x in reversed(list(enumerate(s)))) for s in ss]
    by=defaultdict(list)
    for i,a in enumerate(sh): by[sum(a)].append(i)
    for i,a in enumerate(sh):
        for j in range(i,len(sh)):
            for h in by[sum(a)+sum(sh[j])]:
                if len(lr(a,sh[j],sh[h],2))!=1: continue
                for ii,jj in ([(i,j),(j,i)] if i!=j else [(i,j)]):
                    b=np.zeros(45,dtype=np.int64)
                    for side,sel in zip(sides,(ss[ii],ss[jj],tuple(9-z for z in ss[h]))):
                        for z in sel: b[vi[side[z]]]+=1; b[vi[side[z-1]]]-=1
                    lp=linprog(np.ones(84),A_eq=H.T,b_eq=b,bounds=(0,None),method='highs')
                    assert lp.success
                    w=np.rint(lp.x).astype(np.int64)
                    assert min(w)>=0 and np.array_equal(H.T@w,b)
                    horn.append(np.flatnonzero(w))
assert len(horn)==8499
hc=np.full((8499,max(map(len,horn))),84,dtype=np.uint8)
for j,s in enumerate(horn): hc[j,:len(s)]=s
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    from fractions import Fraction
    w=[Fraction(float(y)).limit_denominator(10000) for y in x]
    q=math.lcm(*(y.denominator for y in w))
    return np.array([int(y*q) for y in w],dtype=object)
def support(t):
    ban={e for m,side in zip(t,gaps) for j,es in enumerate(side) if not m>>j&1 for e in es}
    J=np.array(sorted(set(range(84))-ban),dtype=int)
    M=B[:,J]; k=len(J)
    if not M.sum(axis=1).any(): return J
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x=rat(r.x[:k]); w=M.T@rat(-r.eqlin.marginals)
    assert min(x)>=0 and not (M@x).any() and min(w)>=0 and np.all((x>0)!=(w>0))
    return J[x>0]
def ker(T):
    n=T.shape[1]; p=1009; M=T.copy()%p; piv=[]
    for j in range(n):
        k=len(piv); nz=np.flatnonzero(M[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); M[[i,k]]=M[[k,i]]
        w=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*w)%p; M[k]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv)); Z=np.zeros((n,len(free)),dtype=np.int64)
    Z[free,range(len(free))]=1; Z[piv,:]=-M[:len(piv),free]; Z=(Z+p//2)%p-p//2
    if not (T@Z).any(): return Z
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for v in K.tolist():
        w=list(map(int,v)); g=math.gcd(*w); rows.append([x//g for x in w])
    return np.array(rows,dtype=np.int64).reshape(-1,n).T
@lru_cache(maxsize=100000)
def bits(m):
    if not m: return ()
    b=m&-m; return (b.bit_length()-1,)+bits(m-b)
def atoms(t,J,U):
    G,first,inv=np.unique(ker(B[:,J]),axis=0,return_index=True,return_inverse=True)
    loc={g.tobytes():j for j,g in enumerate(G)}; pairs={}
    for a,g in enumerate(G):
        for b,s in enumerate(G[a:]+g,a):
            c=loc.get(s.tobytes())
            if c is not None: pairs.setdefault(c,(a,b))
    ids=sorted(set(range(len(G)))-pairs.keys()); k=len(ids)
    unit=np.eye(k,dtype=np.int64); ff={c:unit[j] for j,c in enumerate(ids)}
    def expand(c):
        if c not in ff:
            a,b=pairs[c]; ff[c]=expand(a)+expand(b)
        return ff[c]
    F=np.array([expand(i) for i in range(len(G))])
    P=A[J[first[ids]]]@U
    assert np.array_equal(F@G[ids],G) and np.array_equal(F[inv]@P,A[J]@U)
    F=F[inv]; T=B[:,J]@F
    assert not (T@P).any() and k<=64
    masks=np.zeros(85,dtype=np.uint64)
    masks[J]=[sum(1<<int(i) for i in np.flatnonzero(row)) for row in F]
    sets=set(map(int,np.bitwise_or.reduce(masks[hc],axis=1)))
    sets.update(int(masks[i]|masks[l]) for m,side in zip(t,gaps)
                for j,(i,l) in enumerate(side) if m>>j&1)
    out=[]
    for s in sorted(sets,key=lambda s:(s.bit_count(),s)):
        if not any((s&w)==w for w in out): out.append(s)
    return P,T,F,out
def prim(x):
    x=tuple(map(int,x)); g=math.gcd(*x)
    return tuple(a//g for a in x) if g else None
@lru_cache(None)
def rel(n,p):
    if 2**len(p)*3**len(n)>90000: return ()
    out=[]
    for hi in it.product(range(2),repeat=len(p)):
        cap=sum(a*b for a,b in zip(p,hi))
        for lo in it.product(range(3),repeat=len(n)):
            e=sum(a*b for a,b in zip(n,lo))-cap
            if e>0 and not any(l and w<e for l,w in zip(lo,n)):
                out.append((tuple((i,l) for i,l in enumerate(lo) if l),
                            tuple(v+1 for v in hi)))
    return tuple(out)
@lru_cache(maxsize=12)
def moves(d,stage):
    if stage<2:
        rr=range(1,min(4,d)+1) if stage==0 else range(5,d+1)
        def gen():
            for n in rr:
                for h in it.combinations(range(d),n):
                    for z in it.product((-1,1),repeat=n):
                        v=[0]*d
                        for i,j in zip(h,z): v[i]=j
                        yield v
    else:
        def gen():
            for n in range(1,min(5,d)+1):
                for h in it.combinations(range(d),n):
                    for z in it.product((-1,1),repeat=n):
                        v=[0]*d
                        for i,j in zip(h,z): v[i]=j
                        for i in h:
                            v[i]*=2; yield v.copy(); v[i]//=2
    return np.array(list(gen()),dtype=np.int16).reshape(-1,d)
def pack(W):
    a=np.packbits(W,axis=1,bitorder="little")
    return np.pad(a,((0,0),(0,8-a.shape[1]))).copy().view('<u8').ravel()
def pop(x):
    a=x.copy(); a-=(a>>np.uint64(1))&np.uint64(0x5555555555555555)
    a=(a&np.uint64(0x3333333333333333))+((a>>np.uint64(2))&np.uint64(0x3333333333333333))
    return (((a+(a>>np.uint64(4)))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>np.uint64(56)
def inspect_anchor(J,F,T,lo,hi):
    k=len(lo)
    opt=milp(np.ones(k),integrality=np.ones(k),bounds=Bounds(lo,np.where(hi<0,np.inf,hi)),
             constraints=LinearConstraint(T,0,0),options={'time_limit':1.})
    if not opt.success: return None
    x=np.rint(opt.x).astype(np.int64)
    assert not (T@x).any() and np.all(x>=lo) and np.all((hi<0)|(x<=hi))
    s=np.zeros(84,dtype=np.int64); s[J]=F@x
    v=np.rint(np.linalg.lstsq(np.vstack((H,np.eye(45)[[vi[(0,0)],vi[(1,0)],vi[(0,1)]]])),
                              np.r_[s,[0,0,0]],rcond=None)[0]).astype(np.int64)
    assert np.array_equal(H@v,s) and v[vi[(0,0)]]==0
    a,b,nn=[np.diff(v[[vi[p] for p in side]]) for side in sides]
    c=-nn[::-1]; off=a[-1]; off2=b[-1]
    a=a-off; b=b-off2; c=c-off-off2
    p=tuple(tuple(map(int,z)) for z in (a,b,c))
    W=lr(*p,4)
    if len(W)>=4: return (p,"four base words",W)
    v=v-np.array([off*i+(off+off2)*j for i,j in V])
    Z=A[s==0]; r=len(Z)
    lp=linprog(np.r_[np.zeros(21),-np.ones(r)],A_ub=np.c_[-Z,np.eye(r)],
               b_ub=np.zeros(r),bounds=[(None,None)]*21+[(0,1)]*r,method='highs')
    assert lp.success
    u=rat(lp.x[:21]); y=rat(-lp.ineqlin.marginals)
    assert min(Z@u)>=0 and min(y)>=0 and not (y@Z).any() and np.all((Z@u>0)!=(y>0))
    K=ker(Z[y>0]); d=K.shape[1]
    if len(W)==3 and d>=3:
        den=1
        while True:
            hh=np.tile(den*v,(4,1)); hh[:,I]+=den*u
            # First scale the step into the relative interior down.
            if min((H@(v*den))[s>0],default=1)>0: break
            den*=2
        den=1
        while True:
            hh=np.tile(den*v,(4,1)); hh[:,I]+=u
            if np.all((hh[0]@H.T)[np.any(A@K!=0,axis=1)]>0) and min(hh[0]@H.T)>=0: break
            den*=2
        h=1
        while True:
            pts=h*hh.copy(); pts[1:,I]+=K[:,:3].T
            if np.min(pts@H.T)>=0: break
            h*=2
        return ("COUNTEREXAMPLE",p,W,"den",den*h,"numerators",pts.tolist())
    two=lr(*(tuple(2*z for z in a) for a in p),100)
    return (p,W,d,"doubled count capped at 100",len(two))
def certify(J,P,T,F,positive):
    k,d=P.shape; top=2*k; state=None
    unit=sum(s for s in positive if s.bit_count()==1)
    keep=np.uint64(((1<<k)-1)^unit)
    PP=P.astype(np.int16)
    assert np.max(abs(P),initial=0)*2*d<30000
    eq={p for z in T if (p:=prim(z)) is not None}
    eq|={tuple(-a for a in r) for r in eq}
    with Solver(name='g4') as sol:
        add=sol.add_clause
        for i in range(k): add([-k-i-1,i+1])
        for m in positive: add([i+1 for i in bits(m)])
        def rows(rs):
            for r in rs:
                n=sorted((-a,i) for i,a in enumerate(r) if a<0)
                p=sorted((a,i) for i,a in enumerate(r) if a>0)
                for lower,upper in rel(tuple(a for a,i in n),tuple(a for a,i in p)):
                    add([-int(n[j][1]+1+(v-1)*k) for j,v in lower]+
                        [int(i+1+(v-1)*k) for (a,i),v in zip(p,upper)])
        rows(eq)
        extra=set()
        for u,v in it.combinations(eq,2):
            for a,b in zip(u,v):
                if a*b>=0: continue
                r=prim([abs(b)*x+abs(a)*y for x,y in zip(u,v)])
                if r and sum(x!=0 for x in r)<=6: extra.add(r)
        rows(extra-eq)
        seenup=set(); oldbanks=[]
        for stage in range(3):
            aa=[]; bb=[]; uu=[]
            bank=moves(d,stage)
            for i in range(0,len(bank),4096):
                X=bank[i:i+4096]; W=-X@PP.T; ok=np.max(W,axis=1)<=2
                X=X[ok]; W=W[ok]; q=pack(W>=2)
                aa.append(pack(W>=1)&keep&~q); bb.append(q)
                uu.append(X[np.arange(len(X)),np.argmax(X!=0,axis=1)]>0)
            if not aa: continue
            a,b,up=map(np.concatenate,(aa,bb,uu)); order=np.argsort(pop(a)+pop(b),kind='stable')
            a,b,up=a[order],b[order],up[order]; done=np.zeros(len(a),dtype=bool)
            oldbanks.append((a,b,up,done))
            def install(tup,inds):
                nonlocal top,state
                a,b,up,done=tup
                for j in inds:
                    if done[j]: continue
                    done[j]=True; x,y=int(a[j]),int(b[j])
                    if up[j]:
                        if (x,y) in seenup: continue
                        seenup.add((x,y))
                    c=[-i-1 for i in bits(x)]+[-k-i-1 for i in bits(y)]
                    if up[j]: add(c); continue
                    top+=1; m=top; add(c+[m])
                    if state is None: state=m,None; continue
                    g,h=state; g1,h1=top+1,top+2; top+=2
                    add([-g,g1]); add([-m,g1]); add([-g,-m,h1])
                    if h is not None: add([-h,h1]); add([-h,-m])
                    state=g1,h1
            install(oldbanks[-1],range(min(len(a),250)))
            for step in range(80):
                if time.monotonic()-start>257: return 'clock',None
                sol.conf_budget(18000)
                ans=sol.solve_limited()
                if ans is False: return ('sparse','ternary','wider')[stage],None
                if ans is None: break
                yes={i for i in sol.get_model() if 0<i<=2*k}
                f=np.uint64(sum(1<<i for i in range(k) if i+1 not in yes))
                g=np.uint64(sum(1<<i for i in range(k) if k+i+1 not in yes))
                count=0
                for tup in oldbanks:
                    a,b,up,done=tup
                    valid=((a&f)|(b&g))==0
                    if not np.any(valid&up) and np.count_nonzero(valid&~up)<=2: continue
                    inds=np.flatnonzero(valid&~done)[:64]
                    install(tup,inds); count+=len(inds)
                if count: continue
                if stage<2: break
                lo=np.array([int(i+1 in yes)+int(k+i+1 in yes) for i in range(k)])
                hi=np.where(lo<2,lo,-1); r=len(T)
                lp=linprog(np.r_[np.zeros(k),np.ones(2*r)],A_eq=np.c_[T,np.eye(r),-np.eye(r)],
                           b_eq=np.zeros(r),bounds=[(int(l),None if h<0 else int(h)) for l,h in zip(lo,hi)]
                           +[(0,None)]*(2*r),method='highs')
                assert lp.success
                if lp.fun<1e-7: return 'balanced box',inspect_anchor(J,F,T,lo,hi)
                y=rat(lp.eqlin.marginals)
                for w in (T.T@y,-T.T@y):
                    neg=np.flatnonzero(w<0); pos=np.flatnonzero(w>0)
                    if np.any(hi[neg]<0): continue
                    if sum(int(w[i])*int(hi[i]) for i in neg)+sum(int(w[i])*int(lo[i]) for i in pos)<=0: continue
                    add([int(i+1+k*hi[i]) for i in neg]+[-int(i+1+k*(lo[i]-1)) for i in pos if lo[i]])
                    break
                else: raise ArithmeticError("unverified separating clause")
        return 'budget',None

def cost(m):
    z=[0]+[i+1 for i in range(7) if m>>i&1]+[8]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(z,z[1:]))
cs=list(map(cost,range(128))); rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
groups=defaultdict(list)
for t in it.combinations_with_replacement(range(128),3):
    s=[cs[m] for m in t]; hi=max(s); c=sum(s)
    if c<=13 and hi>=10 and t<=tuple(sorted(rev[m] for m in t)):
        groups[hi,c].append(t)
print("remaining low-cost orbits with one side cost >=10",sorted((k,len(v)) for k,v in groups.items()),flush=True)
for key in sorted(groups,key=lambda t:(-t[0],t[1])):
    hist=Counter(); digest=hashlib.sha256(); misses=[]
    for t in groups[key]:
        if time.monotonic()-start>257: break
        J=support(t); possible=np.zeros(85,dtype=bool); possible[J]=True
        obj=None
        if not np.all(np.any(possible[hc],axis=1)): outcome='forced Horn equality'
        else:
            U=ker(A[~possible[:84]]); P,T,F,pos=atoms(t,J,U)
            outcome,obj=certify(J,P,T,F,pos)
        hist[outcome]+=1
        if outcome in ('budget','balanced box','clock'):
            misses.append((t,outcome))
            if obj is not None and (len(misses)<=2 or obj[0]=='COUNTEREXAMPLE'):
                print("actual reconstructed fiber",t,obj,flush=True)
            if obj is not None and obj[0]=='COUNTEREXAMPLE': raise SystemExit
        else: digest.update(bytes(t))
    print("(highest single-side cost,total cost)",key,"tested",sum(hist.values()),"of",len(groups[key]),
          "outcomes",sorted(hist.items()),"unresolved",misses[:8],
          "certified-mask digest",digest.hexdigest(),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>257: break
```
