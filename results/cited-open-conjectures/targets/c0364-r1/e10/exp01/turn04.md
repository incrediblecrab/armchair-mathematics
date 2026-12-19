```python
import ctypes as C, ctypes.util, re, time, hashlib, json
from itertools import combinations, islice
from collections import Counter

def tableaux(L,M,N):
    n=len(L)
    if sum(L)+sum(M)!=sum(N) or any(x>y for x,y in zip(L,N)): return
    G=[[0]*v for v in N]; used=[0]*n
    cells=[(i,j) for i in range(n) for j in range(N[i]-1,L[i]-1,-1)]
    def f(t):
        if t==len(cells):
            yield tuple(tuple(row[l:]) for row,l in zip(G,L)); return
        i,j=cells[t]
        low=1+(G[i-1][j] if i else 0)
        high=G[i][j+1] if j+1<N[i] else i+1
        for v in range(low,min(high,i+1)+1):
            k=v-1
            if used[k]==M[k] or (k and used[k]==used[k-1]): continue
            used[k]+=1; G[i][j]=v
            yield from f(t+1)
            used[k]-=1; G[i][j]=0
    yield from f(0)

horn=[]
for n in range(1,8):
    S=list(combinations(range(8),n))
    tau={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    sizes={}
    for s in S: sizes.setdefault(sum(tau[s]),[]).append(s)
    for i in S:
        for j in S:
            for k in sizes.get(sum(tau[i])+sum(tau[j]),()):
                if len(list(islice(tableaux(tau[i],tau[j],tau[k]),2)))==1:
                    horn.append((i,j,k))
assert len(horn)==8499

z=C.CDLL(ctypes.util.find_library("z3"))
def api(n,args,ret):
    f=getattr(z,n); f.argtypes=args; f.restype=ret; return f
P=C.c_void_p
cfg=api("Z3_mk_config",[],P); ctx=api("Z3_mk_context",[P],P)
dcfg=api("Z3_del_config",[P],None); dctx=api("Z3_del_context",[P],None)
ev=api("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
def plus(terms):
    t=[str(x) for x in terms if str(x)!="0"]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"
def minus(x,y): return f"(- {x} {y})"
idx=[(i,j) for i in range(1,9) for j in range(1,i+1)]
def slacks(X,L,add,sub):
    out=[]
    def a(i,j): return X.get((i,j),0)
    for i,j in idx:
        out.append(a(i,j))
        if i>=2:
            out.append(sub(add([L[i-2]]+[a(i-1,t) for t in range(1,j)]),
                           add([L[i-1]]+[a(i,t) for t in range(1,j+1)])))
        if j>=2:
            out.append(sub(add(a(t,j-1) for t in range(j-1,i)),
                           add(a(t,j) for t in range(j,i+1))))
    return out
def hval(t,B):
    return sum(B[0][i] for i in t[0])+sum(B[1][i] for i in t[1])-sum(B[2][i] for i in t[2])
def hexpr(t):
    return minus(plus([f"L{x+1}" for x in t[0]]+[f"M{x+1}" for x in t[1]]),
                 plus(f"N{x+1}" for x in t[2]))
def bare(X): return slacks(X,(0,)*8,sum,lambda a,b:a-b)
def bounds(D): return frozenset((i,-x) for i,x in enumerate(bare(D)) if x<0)
def merge(*terms):
    d={}
    for S in terms:
        for i,k in S: d[i]=max(k,d.get(i,0))
    return frozenset(d.items())
def weight(S): return sum(k for i,k in S),len(S),tuple(sorted(S))
def implied(S,T):  # Does meeting S also meet T?
    d=dict(S)
    return all(d.get(i,0)>=k for i,k in T)
def test(p,q,r,seconds):
    start=time.monotonic(); cf=cfg(); c=ctx(cf); dcfg(cf)
    def run(text):
        ans=ev(c,text.encode()).decode().strip()
        if "(error " in ans: raise ValueError(ans[:1000])
        return ans
    code=["(set-option :timeout 7000)"]
    def decl(n): code.append(f"(declare-const {n} Int)")
    def define(n,x): code.append(f"(define-fun {n} () Int {x})")
    def ass(x): code.append(f"(assert {x})")
    def ge(x,y): ass(f"(>= {x} {y})")
    def eq(x,y): ass(f"(= {x} {y})")
    X={}
    for i in range(1,9):
        decl(f"L{i}")
        for j in range(1,i+1):
            name=f"a{i}{j}"
            if i>=3 and j<=2: define(name,int((j==1 and i==p) or (j==2 and i==q)))
            elif (j==3 and i>r) or (i,j) in ((2,1),(8,8)): define(name,0)
            else: decl(name)
            X[i,j]=name
    for i in range(1,9):
        define(f"M{i}",plus(X[t,i] for t in range(i,9)))
        define(f"N{i}",plus([f"L{i}"]+[X[i,t] for t in range(1,i+1)]))
    for k in "LMN":
        for i in range(1,8): ge(f"{k}{i}",f"{k}{i+1}")
    eq("L8",0)
    for k in "LM":
        ge(f"{k}1",5); eq(f"{k}1",f"{k}2"); eq(f"{k}2",f"{k}3")
    eq("N1","N2"); eq("a11","(- M1 1)"); eq("a22","a11"); ge(X[r,3],1)
    for i,e in enumerate(slacks(X,[f"L{j}" for j in range(1,9)],plus,minus)):
        define(f"s{i}",e); ge(f"s{i}",0)
    for k in "LMN":
        define("cost"+k,plus(f"(ite (= {k}{i} {k}{j}) 1 0)" for i,j in combinations(range(1,9),2)))
        ge(9,"cost"+k)
    ge(13,"(+ costL costM costN)")
    for i in range(1,8):
        define(f"d{i}",minus(plus(f"{k}{t}" for k in "LM" for t in range(1,i+1)),plus(f"N{t}" for t in range(1,i+1))))
        ge(f"d{i}",2 if 2<=i<=6 else 1)
    ass("(or "+" ".join(f"(>= d{i} 4)" for i in range(3,8))+")")
    for t in horn:
        if len(t[0]) in (1,7): ge(hexpr(t),1)
    run("\n".join(code))
    certs={}; seenhorn=set(); fibers={}; total=0; minrec=None
    def get():
        names=[f"{k}{i}" for k in "LMN" for i in range(1,9)]+list(X.values())
        ans=run("(get-value ("+" ".join(names)+"))")
        d={k:int(a) for k,a in re.findall(r"\((\w+) (\d+)\)",ans)}
        return tuple(tuple(d[f"{k}{i}"] for i in range(1,9)) for k in "LMN"),{ij:d[v] for ij,v in X.items()}
    def install(T,ds):
        assert len(set(ds))==3 and all(any(v for v in d) for d in ds)
        assert T==merge(*(bounds(dict(zip(idx,d))) for d in ds))
        if any(implied(T,U) for U in certs): return False
        certs[T]=ds
        run("(assert (not (and "+" ".join(f"(>= s{i} {v})" for i,v in sorted(T))+")))")
        return True
    status="budget"
    while time.monotonic()-start<seconds:
        status=run("(check-sat)")
        if status!="sat": break
        B,x=get()
        bad=[t for t in horn if hval(t,B)<1]
        if bad:
            assert not seenhorn.intersection(bad)
            seenhorn.update(bad)
            run("\n".join(f"(assert (>= {hexpr(t)} 1))" for t in bad)); continue
        if B not in fibers:
            fibers[B]=[tuple(row.count(j) for i,j in idx for row in (T[i-1],)) for T in tableaux(*B)]
        allY=fibers[B]; total+=1
        if minrec is None or len(allY)<minrec[0]: minrec=(len(allY),B)
        x0=tuple(x[i] for i in idx); assert x0 in allY
        if len(allY)<4:
            print("LOW",(p,q,r),B,allY,flush=True); break
        opts=[]
        for y in allY:
            if y!=x0:
                d=tuple(b-a for a,b in zip(x0,y))
                opts.append((bounds(dict(zip(idx,d))),d))
        opts.sort(key=lambda t:weight(t[0]))
        # Choose several small simultaneous slack certificates. Each applies
        # on an unbounded region, irrespective of the entire boundary size.
        pool=opts[:18]
        trials=sorted(((merge(a[0],b[0],c[0]),(a[1],b[1],c[1]))
                       for a,b,c in combinations(pool,3)),key=lambda t:weight(t[0]))
        nadd=0
        for T,ds in trials:
            if install(T,ds): nadd+=1
            if nadd==14: break
        assert nadd
        status="budget"
    dctx(c)
    digest=hashlib.sha256(repr(sorted((tuple(sorted(t)),ds) for t,ds in certs.items())).encode()).hexdigest()
    print("flag",(p,q,r),"status",status,"models",total,"distinct boundaries",len(fibers),
          "Horn cuts",len(seenhorn),"verified three-displacement certificates",len(certs),
          "minimum full fiber",minrec,"digest",digest,"seconds",round(time.monotonic()-start,1),flush=True)

for p,q,r in [(5,6,7),(4,5,6),(5,6,8),(4,5,7),(4,5,8)]:
    test(p,q,r,44)
```
