```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import cache
import ctypes as ct
from ctypes.util import find_library
import numpy as np
import re, time

start=time.monotonic()
E=[(r,i) for r in range(3) for i in range(r,8) if (r,i)!=(1,7)]
n=len(E)+7
names=["z%d"%i for i in range(n)]
eye=np.eye(n,dtype=np.int64)
zero=0*eye[0]
def add(xs): return sum(xs,zero)
x=[[eye[E.index((r,i))] if (r,i) in E else zero for i in range(8)] for r in range(3)]
d=eye[len(E):]
rows=np.array([add(xs) for xs in x])
w=np.array([add(x[r][i] for r in range(3)) for i in range(8)])
q=rows[1]; p=rows[0]-q
l=np.array([add(d[i:]) for i in range(8)]); v=l+w
def bd(t): return tuple(map(int,l@t)),int(p@t),int(q@t),tuple(map(int,v@t))
def enum(boundary):
    L,P,Q,V=boundary
    wt=[b-a for a,b in zip(L,V)]
    def walk(i,left,prev,path):
        if i==8:
            if not any(left):
                yield np.array([path[j][r] for r,j in E]+[a-b for a,b in zip(L,L[1:])],dtype=np.int64)
            return
        for c in range(max(0,wt[i]-left[0]-left[1]),min(left[2],wt[i],left[2]-left[1])+1):
            for b in range(max(0,wt[i]-c-left[0]),min(left[1],wt[i]-c,P+left[1]-left[0])+1):
                u=(wt[i]-b-c,b,c)
                if i and any(L[i-1]-L[i]+sum(prev[:r])<sum(u[:r+1]) for r in range(3)): continue
                yield from walk(i+1,tuple(a-b for a,b in zip(left,u)),u,path+(u,))
    yield from walk(0,(P+Q,Q,Q),None,())

A={}
def ge(a,b):
    if np.any(a): A[tuple(a)]=max(A.get(tuple(a),b),b)
    else: assert b<=0
for j in range(len(E)): ge(eye[j],0)
for i in range(7):
    ge(d[i],1); ge(v[i]-v[i+1],1)
ge(p,1); ge(q,2)
for r in range(2):
    for i in range(8): ge(add(x[r][:i])-add(x[r+1][:i+1]),0)
for i in range(7):
    for r in range(3): ge(d[i]+add(x[s][i] for s in range(r))-add(x[s][i+1] for s in range(r+1)),0)
AM=np.array(list(A)); rhs=np.array(list(A.values()))
@cache
def rigid(a,b,c):
    if any(max(x,y)>z for x,y,z in zip(a,b,c)): return False
    r=len(a); cells=[(i,j) for i in range(r) for j in range(c[i]-1,a[i]-1,-1)]
    used,grid=[0]*r,{}
    def rec(t):
        if t==len(cells): return 1
        i,j=cells[t]; cnt=0
        for k in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),r-1)+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]): continue
            used[k]+=1; grid[i,j]=k
            cnt+=rec(t+1)
            del grid[i,j]; used[k]-=1
            if cnt>=2: break
        return cnt
    return rec(0)==1
F=[]; total=0
for r in range(1,8):
    S=list(combinations(range(8),r))
    part={I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in S}
    groups=defaultdict(list)
    for I in S: groups[sum(part[I])].append(I)
    forms=set()
    for I in S:
        for J in S:
            for K in groups[sum(part[I])+sum(part[J])]:
                if rigid(part[I],part[J],part[K]):
                    total+=1
                    forms.add(tuple(-i for i in I)+K+(int(0 in J),sum(j<3 for j in J)))
    arr=np.array(sorted(forms))
    for h in arr:
        if np.count_nonzero(np.all(arr<=h,axis=1))==1:
            F.append((tuple(-h[:r]),tuple(h[r:2*r]),h[-2],h[-1]))
assert (total,len(F))==(8499,1161)
HM=np.array([add(l[i] for i in I)-add(v[k] for k in K)+a*p+b*q for I,K,a,b in F])
def lin(a):
    s=[v if k==1 else ("(- %s)"%v if k==-1 else "(* %d %s)"%(k,v)) for k,v in zip(a,names) if k]
    return "0" if not s else s[0] if len(s)==1 else "(+ "+" ".join(s)+")"

z=ct.CDLL(find_library("z3")); ptr=ct.c_void_p; cp=ct.c_char_p
def api(n,ret,*args):
    f=getattr(z,"Z3_"+n); f.restype=ret; f.argtypes=args; return f
cfg=api("mk_config",ptr)()
ctx=api("mk_context",ptr,ptr)(cfg)
run=api("eval_smtlib2_string",cp,ptr,cp)
def smt(lines):
    out=run(ctx,("\n".join(lines) if not isinstance(lines,str) else lines).encode()).decode().strip()
    if "error" in out: raise ValueError(out[:2000])
    return out
smt(["(set-option :timeout 15000)"]+["(declare-const %s Int)"%v for v in names]+
    ["(define-fun s%d () Int (- %s %d))\n(assert (>= s%d 0))"%(i,lin(a),b,i) for i,(a,b) in enumerate(zip(AM,rhs))]+
    ["(assert (= %s 0))"%lin(rows[1]-rows[2])])
ids=set()
def addhorn(js):
    new=sorted(set(map(int,js))-ids); ids.update(new)
    smt(["(assert (>= %s 2))"%lin(HM[i]) for i in new])
addhorn(i for i,h in enumerate(F) if len(h[0]) in (1,7))
def norm(m):
    return tuple(map(int,m))
def oriented(m): return next(z for z in m if z)!=abs(next(z for z in m if z))
def requirement(m):
    return tuple((int(i),int(-t)) for i,t in enumerate(AM@m) if t<0)
def pred(req):
    return "(and "+" ".join("(>= s%d %d)"%t for t in req)+")" if req else "true"
used=set(); countpos=0; countneg=0
def register(ms):
    global countpos,countneg
    out=[]
    for m in ms:
        k=norm(m)
        if k in used: continue
        assert any(k) and not any(rows@m) and not any(w@m) and not any(m[len(E):])
        used.add(k); pr=pred(requirement(m))
        if oriented(m):
            countneg+=1
            out.append("(assert (not %s))"%pr)
        else:
            i=countpos; countpos+=1
            out+=["(define-fun u%d () Bool %s)"%(i,pr),"(declare-const a%d Bool)"%i,"(declare-const b%d Bool)"%i,
                  "(assert (=> u%d a%d))"%(i,i)]
            if i:
                out+=["(assert (=> a%d a%d))"%(i-1,i),"(assert (=> b%d b%d))"%(i-1,i),
                      "(assert (=> (and a%d u%d) b%d))"%(i-1,i,i),"(assert (not (and b%d u%d)))"%(i-1,i)]
    if out: smt(out)

rect=[x[r][i]-x[r][j]-x[s][i]+x[s][j] for r,s in combinations(range(3),2)
      for i,j in combinations(range(8),2) if all(e in E for e in ((r,i),(r,j),(s,i),(s,j)))]
signed=rect+[-m for m in rect]
register(signed)
# Pool supplies short generalizing witnesses. Every displacement is checked in
# row coordinates; the alternatives need not be supported on the anchor chain.
pool={norm(a+b) for j,a in enumerate(signed) for b in signed[j:]}
pool.discard(norm(zero)); pool.update(map(norm,signed))
pool=np.array(sorted(pool))
need=np.maximum(-(pool@AM.T),0)
cost=need.sum(axis=1)*10+(need>0).sum(axis=1)
order=np.argsort(cost,kind="stable")
pool=pool[order]; need=need[order]
negative=np.array([oriented(m) for m in pool])
# Pre-group equal capacities only for storage; moves themselves stay distinct.
print("pool, rectangle moves, Horn forms",len(pool),len(signed),len(HM),flush=True)
stats=Counter()
last=None
for it in range(12000):
    if time.monotonic()-start>258: break
    st=smt("(check-sat)")
    if st!="sat":
        print("solver result",st, ("reason "+smt("(get-info :reason-unknown)") if st=="unknown" else ""),flush=True)
        break
    ans=smt("(get-value ("+" ".join(names)+"))")
    vals=dict(re.findall(r"\((z\d+)\s+(\d+)\)",ans))
    assert len(vals)==n,ans
    t=np.array([int(vals[a]) for a in names])
    slack=AM@t-rhs; assert min(slack)>=0 and (rows[1]-rows[2])@t==0
    h=HM@t
    bad=np.flatnonzero(h<2)
    if len(bad):
        addhorn(sorted(bad,key=lambda i:(h[i],sum(abs(HM[i])),int(i)))[:12]); stats["Horn"]+=1
    ok=np.all(need<=slack,axis=1)
    ni=np.flatnonzero(ok&negative); pi=np.flatnonzero(ok&~negative)
    if len(ni) or len(pi)>=3:
        register(pool[i] for i in ni[:12])
        register(pool[i] for i in pi[:12])
        stats["short"]+=1
    elif not len(bad):
        boundary=bd(t); opts=[]
        for a in enum(boundary):
            if np.array_equal(a,t): continue
            opts.append(a-t)
            if len(opts)>=100: break
        assert all(min(AM@(t+m)-rhs)>=0 for m in opts)
        if len(opts)<3 and not any(oriented(m) for m in opts):
            print("small fiber (superset)",boundary,"count",len(opts)+1,"anchor",t.tolist(),flush=True)
            break
        opts.sort(key=lambda m:(sum(b for i,b in requirement(m)),sum(abs(m)),norm(m)))
        register([m for m in opts if oriented(m)][:10]+[m for m in opts if not oriented(m)][:10])
        stats["enumerated"]+=1
        last=boundary
    if it%100==0 or it<3:
        print("iteration",it,"Horn",len(ids),"+/- moves",countpos,countneg,"kinds",dict(stats),
              "elapsed",round(time.monotonic()-start,1),flush=True)
else: st="iteration cap"
print("stopping iteration/status",it,st,"Horn",len(ids),"moves",countpos,countneg,
      "cuts",dict(stats),"last enumerated boundary",last,"elapsed",round(time.monotonic()-start,2),flush=True)
```


