```python
from itertools import combinations, product
from functools import lru_cache, reduce
from math import gcd
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Joint leading triple plateau, all trailing supports unrestricted.
# At delta_1=0 the first three cuts are zero, so feasibility of a
# subtraction needs only the rank-five tail Horn inequalities and
# partition inequalities. No expensive polyhedral projection.
start=time.monotonic()
@lru_cache(maxsize=60000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    t={}; u=[0]*len(m); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple("".join(str(1+t[i,j]) for j in range(l[i],n[i]))
                             for i in range(len(n))))
            return
        i,j=cells[k]
        for s in range(t.get((i-1,j),-1)+1,min(i,t.get((i,j+1),len(m)-1))+1):
            if u[s]==m[s] or (s and u[s]>=u[s-1]): continue
            t[i,j]=s; u[s]+=1
            visit(k+1)
            u[s]-=1; del t[i,j]
            if len(out)==cap: break
    visit(0)
    return tuple(out)

@lru_cache(None)
def horns(n):
    out=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for i,j in product(S,repeat=2):
            for k in by.get(sum(sh[i])+sum(sh[j]),()):
                if len(tabs(sh[i],sh[j],sh[k],2))==1: out.append((i,j,k))
    return out

N=14
E=np.eye(N,dtype=np.int32)
def boundary(y,t):
    def side(g):
        g=(0,0)+tuple(map(int,g))
        return tuple(sum(g[i:]) for i in range(8))
    l,m=side(y[:5]),side(y[5:10])
    d=(0,t,2*t,3*t)+tuple(map(int,y[10:]))+(0,)
    return l,m,tuple(l[i]+m[i]+d[i]-d[i+1] for i in range(8))
def coords(l,m,n):
    d=np.cumsum([a+b-c for a,b,c in zip(l,m,n)])
    return tuple(l[i]-l[i+1] for i in range(2,7))+tuple(m[i]-m[i+1] for i in range(2,7))+tuple(map(int,d[3:7]))
def swap(y): return y[5:10]+y[:5]+y[10:]
P=np.array([boundary([0]*N,1)]+[boundary(e,0) for e in E],dtype=int).transpose(1,2,0)
def hornrows(p):
    hs=horns(p.shape[1])
    val={s:p[:,s,:].sum(1) for h in hs for s in h}
    return [(len(i),val[i][0]+val[j][1]-val[k][2]) for i,j,k in hs]
assert len(horns(8))==8499
G=P[:,:7]-P[:,1:]
def norm(h,k):
    c=int(h[0])-k; a=tuple(map(int,h[1:]))
    g=reduce(gcd,map(abs,a),0)
    if not g:
        assert c>=0
        return None
    return (c//g,)+tuple(v//g for v in a)
def put(dic,h,k=0):
    v=norm(h,k)
    if v: dic[v[1:]]=max(dic.get(v[1:],-10**9),-v[0])
allC={}; easy={}
for r,h in hornrows(P):
    put(allC,h,1)
    if r in (1,7): put(easy,h,1)
for h in list(G.reshape(-1,N+1))+list(P[:,7]):
    put(easy,h)
for i in (0,1): put(easy,P[i,0],5)
for i in range(10,14): put(easy,(0,)+tuple(E[i]),2 if i<13 else 1)
for a,k in easy.items(): allC[a]=max(k,allC.get(a,-10**9))
fac=set()
for _,h in hornrows(P[:,3:]):
    v=norm((0,)+tuple(h[1:]),0)
    if v: fac.add(v[1:])
for h in list(G.reshape(-1,N+1))+list(P[:,7]):
    v=norm((0,)+tuple(h[1:]),0)
    if v: fac.add(v[1:])
H=sorted(fac); A=np.array(H,dtype=np.int32)
lb=np.array([allC.get(h,-10**8) for h in H])
print("residual rows",len(allC),"initial rows",len(easy),"cone normals",len(H),
      "known lower bounds",sum(lb>-10**8),flush=True)

# Generate subtraction directions from actual rank-five LR tableaux.
# They are used only for minimizing witnesses; no completeness assumed.
@lru_cache(None)
def parts(area,w,k):
    if k==0: return ((),) if area==0 else ()
    return tuple((v,)+u for v in range((area+k-1)//k,min(area,w)+1)
                 for u in parts(area-v,v,k-1))
ins=[a+(0,) for area in range(9) for a in parts(area,2,4)]
feas=set()
for a,b in product(ins,repeat=2):
    for w in parts(sum(a)+sum(b),a[0]+b[0],5):
        if tabs(a,b,w,1):
            l=(a[0],)*3+a; m=(b[0],)*3+b; n=(a[0]+b[0],)*3+w
            feas.add(coords(l,m,n))
zero=(0,)*N
rays=[]
for y in sorted(feas-{zero},key=lambda v:(sum(v[:10]),v)):
    if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays):
        rays.append(y)
rays.extend(tuple(map(int,E[i])) for i in (0,5))
rays.sort(key=lambda r:(int(any(r[10:])),sum(r[:10]),r))
for r in rays:
    assert min(A@r)>=0 and tabs(*boundary(r,0),1)
print("certified reduction directions",len(rays),"seconds",round(time.monotonic()-start,2),flush=True)

z=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(z,"Z3_"+n); f.restype=ret; f.argtypes=args
    return f
cfg=api("mk_config",ptr)(); ctx=api("mk_context",ptr,ptr)(cfg)
ev=api("eval_smtlib2_string",cs,ptr,cs)
def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
names=["x%d"%i for i in range(N)]
def lin(a,c=0):
    terms=[str(c)] if c else []
    for v,s in zip(a,names):
        if v: terms.append(s if v==1 else "(* %d %s)"%(v,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def ge(a,k): return "(assert (>= %s %d))"%(lin(a),k)
cmd=["(set-option :timeout 6000)"]+["(declare-const %s Int)"%s for s in names]
cmd+=["(define-fun h%d () Int %s)"%(i,lin(a)) for i,a in enumerate(H)]
cmd += [ge(a,k) for a,k in easy.items()]
cost=[]
for side in range(3):
    for i,j in combinations(range(8),2):
        v=P[side,i]-P[side,j]
        if np.any(v): cost.append("(ite (= %s 0) 1 0)"%lin(v[1:],v[0]))
assert len(cost)==75
cmd.append("(assert (<= (+ "+" ".join(cost)+") 4))")
assert smt("\n".join(cmd))==""
other=[(a,k) for a,k in allC.items() if k>easy.get(a,-10**9)]
Ac=np.array([a for a,k in other]); kc=np.array([k for a,k in other])
added=set()
seeds={}; counters=Counter(); scores=[]
def block(y):
    if y in seeds: return False
    ts=tabs(*boundary(y,1),4); assert len(ts)==4
    a=A@y
    ids=np.flatnonzero(a>lb)
    # Dropping automatically satisfied literals uses ALL residual rows.
    # Post the lower bounds used for simplification to the lazy solver.
    al=["(< h%d %d)"%(i,a[i]) for i in ids]
    cmd="(assert "+("(or "+" ".join(al)+")" if len(al) else "false")+")"
    assert smt(cmd)==""
    seeds[y]=ts; scores.append(a)
    return True
def shrink(y,rr):
    for r in rr:
        if any(a<b for a,b in zip(y[:10],r[:10])): continue
        while True:
            yy=tuple(a-b for a,b in zip(y,r))
            if min(yy)<0 or len(tabs(*boundary(yy,1),4))<4: break
            y=yy
    return y
# Establish the exact bounds used when shortening a blocking clause.
assert smt("\n".join(ge(h,int(k)) for h,k in zip(H,lb) if k>-10**8))==""
status="budget"
for it in range(1500):
    if time.monotonic()-start>245: break
    res=smt("(check-sat)")
    if res!="sat":
        status=res
        if res=="unknown": print("reason",smt("(get-info :reason-unknown)"),flush=True)
        break
    vals=smt("(get-value ("+" ".join(names)+"))")
    y=tuple(map(int,re.findall(r"\(x\d+ (\d+)\)",vals))); assert len(y)==N
    violated=np.flatnonzero(Ac@y<kc)
    if len(violated):
        ids=[int(i) for i in violated if int(i) not in added]; assert ids
        assert smt("\n".join(ge(*other[i]) for i in ids))==""
        added.update(ids); counters["Horn refinement"]+=1; continue
    assert not any(np.all(s<=A@y) for s in scores)
    ts=tabs(*boundary(y,1),4)
    if len(ts)<4:
        print("LOW",y,boundary(y,1),ts,flush=True); status="low"; break
    found=False
    for rr in (rays,rays[::-1]):
        a=shrink(y,rr)
        assert np.min(A@(np.array(y)-a))>=0
        found|=block(a)
        block(swap(a))
    assert found
    counters["certified model"]+=1
    if counters["certified model"] in (1,5,20,50,100,200,500):
        print("progress",it,dict(counters),"seeds",len(seeds),"example",a,boundary(a,1),
              "seconds",round(time.monotonic()-start,2),flush=True)
print("final",status,dict(counters),"refinement rows",len(added),"four-tableau seeds",len(seeds),
      "width-pair histogram",sorted(Counter((sum(y[:5]),sum(y[5:10])) for y in seeds).items()),
      "SHA256",hashlib.sha256(repr(sorted(seeds.items())).encode()).hexdigest(),
      "seconds",round(time.monotonic()-start,2),flush=True)
if len(seeds)<=40: print("seed coordinates",sorted(seeds),flush=True)
```
