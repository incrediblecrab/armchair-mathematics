```python
import ctypes as C
import ctypes.util
import itertools as it
import re
import time
from functools import lru_cache

# Unbounded detached-bottom search. Restrict to the outstanding rank-eight
# regime: wall cost <=13, Horn-strict, with no non-Weyl slack-one facets.
# A certificate here is UNSAT over a SUPERSET of that regime, not a box scan.
start = time.monotonic()
try:
    import z3
except ImportError:
    z3 = None

def solver():
    if z3 is not None:
        s = z3.Solver()
        def query(text, names):
            s.reset()
            s.set(timeout=16000)
            s.from_string(text)
            ans = str(s.check())
            return ans, ([s.model().eval(z3.Int(n), model_completion=True).as_long()
                          for n in names] if ans == 'sat' else [])
        return query
    libname = ctypes.util.find_library("z3")
    if not libname:
        return None
    lib = C.CDLL(libname)
    def bind(n, restype, *args):
        f=getattr(lib,n); f.restype=restype; f.argtypes=args; return f
    P=C.c_void_p
    cfg=bind("Z3_mk_config",P)()
    ctx=bind("Z3_mk_context",P,P)(cfg)
    bind("Z3_del_config",None,P)(cfg)
    ev=bind("Z3_eval_smtlib2_string",C.c_char_p,P,C.c_char_p)
    def query(text,names):
        cmd="(reset)\n(set-option :timeout 16000)\n"+text+"\n(check-sat)"
        ans=ev(ctx,cmd.encode()).decode().strip()
        if ans!="sat": return ans,[]
        vals=ev(ctx,("(get-value ("+" ".join(names)+"))").encode()).decode()
        dic={n:int(x) for n,x in re.findall(r"\((\w+)\s+(\d+)\)",vals)}
        return ans,[dic[n] for n in names]
    return query

def lr(a,b,g,cap=2):
    n=len(g); a=tuple(a)+(0,)*(n-len(a)); b=tuple(b)+(0,)*(n-len(b))
    if sum(g)!=sum(a)+sum(b) or any(t<s or t-s>b[0] for s,t in zip(a,g)): return 0
    @lru_cache(None)
    def row(i, old, upper):
        if i==n: return 1
        w=g[i]-a[i]; h=[]; l=[]
        for j in range(i+1):
            h.append(min(b[j]-old[j],old[j-1]-old[j] if j else w))
            k=j+n-1-i
            l.append(max(0,(b[k] if k<n else 0)-old[j]))
        if any(x>y for x,y in zip(l,h)): return 0
        v=[0]*(i+1)
        def fill(j,used):
            if j>i:
                nxt=list(old); pref=[]; s=0
                for t,z in enumerate(v): nxt[t]+=z;s+=z;pref.append(s)
                return row(i+1,tuple(nxt),tuple(pref))
            H=min(h[j],w-used-sum(l[j+1:]))
            if i: H=min(H,a[i-1]-a[i]+(upper[j-1] if j else 0)-used)
            L=max(l[j],w-used-sum(h[j+1:]))
            ans=0
            for z in range(L,H+1):
                v[j]=z;ans+=fill(j+1,used+z)
                if ans>=cap:return cap
            return ans
        return fill(0,0)
    return row(0,(0,)*n,())

# Generate the rank-seven Horn forms exactly from coefficient-one subset triples.
def horns():
    H=[]
    for r in range(1,7):
        S=list(it.combinations(range(7),r))
        shp={s:tuple(s[j]-j for j in reversed(range(r))) for s in S}
        buckets={}
        for s in S:buckets.setdefault(sum(shp[s]),[]).append(s)
        for I in S:
            for J in S:
                for K in buckets.get(sum(shp[I])+sum(shp[J]),[]):
                    if lr(shp[I],shp[J],shp[K])==1:H.append((I,J,K))
    return H

A=["a"+str(j) for j in range(7)]
V=["v"+str(j) for j in range(7)]
names=A+V+["p","q","r"]
B=["p","p","q","q","r","r","0"]
corners=(1,3,5)
def plus(x): return "(+ "+" ".join(x)+" 0)"
def sub(x,y):return f"(- {x} {y})"
def ge(x,k):return f"(>= {x} {k})"
def eq(x,k):return f"(= {x} {k})"
def dis(xs):return "(or "+" ".join(xs)+" false)"
def smtassert(s):return "(assert "+s+")\n"

def scan():
    query=solver()
    if query is None:
        print("No exact SMT backend available; no unbounded result.");return
    H=horns()
    print("rank-seven proper Horn forms",len(H),flush=True)
    hf=lambda I,J,K:sub(plus([A[i] for i in I]+[B[j] for j in J]),plus([V[k] for k in K]))
    hforms=[hf(*t) for t in H]
    bounds=[1 if len(I)==1 else 2 for I,J,K in H]
    decl="\n".join("(declare-const "+n+" Int)" for n in names)+"\n"
    cond=[eq(A[-1],0),ge(V[-1],0),ge("r",1),ge(sub("p","q"),1),ge(sub("q","r"),1),
          eq(sub(plus(A+B),plus(V)),1)]
    walls=[sub(x[i],x[i+1]) for x in (A,V) for i in range(6)]
    cond += [ge(x,0) for x in walls]
    # The mu side costs four; any tie to row eight on the other two
    # sides only tightens this necessary bound.
    cond += ["(<= "+plus([f"(ite (= {x[i]} {x[j]}) 1 0)"
                          for x in (A,V) for i in range(7) for j in range(i+1,7)])+" 9)"]
    singleton_forms={i:[(u,hf((u,),(i,),(u+i,))) for u in range(7-i)] for i in corners}
    # Each rank-seven parent costs <=9+4<15. Thus if its fiber is
    # a point it must have a tight proper Horn facet (the strict dimension
    # is 15 minus its wall cost). Only these singleton facets can be tight.
    for i in corners:cond.append(dis([eq(f,1) for u,f in singleton_forms[i]]))
    # Add violated middle-rank lower bounds lazily. Every such bound is
    # itself an original rank-eight inequality with the SAME three subsets.
    active={k for k,(I,J,K) in enumerate(H) if len(I)==1}
    cuts=set()
    stats={"models":0,"valid_models":0,"nonrigid_parent_cuts":0,"iterations":0}
    def fmt(m):return (m[:7],m[7:14],m[14:])
    while time.monotonic()-start<230:
        text=decl+"".join(map(smtassert,cond))+''.join(smtassert(ge(hforms[k],bounds[k])) for k in sorted(active))+''.join(smtassert(x) for x in sorted(cuts))
        ans,m=query(text,names);stats["iterations"]+=1
        if ans!="sat":
            print("STATUS",ans,"activeHorn",len(active),"cuts",len(cuts),stats,flush=True);return
        stats["models"]+=1
        a,g,pqr=fmt(m);p,q,r=pqr;mu=[p,p,q,q,r,r,0]
        bad=[]
        for k,(I,J,K) in enumerate(H):
            if k not in active and sum(a[i] for i in I)+sum(mu[i] for i in J)-sum(g[i] for i in K)<bounds[k]:
                bad.append(k)
        if bad:
            active.update(bad);continue
        stats["valid_models"]+=1
        counts=[]
        for i in corners:
            b=mu[:];b[i]-=1
            c=lr(a,b,g);counts.append(c)
            assert c>0
            if c==1:continue
            # If a target lies on a face containing this parent's minimal
            # Horn-cone face, its real hive dimension cannot decrease
            # (scale the target and subtract this boundary). Fulton's
            # theorem then rules out a coefficient-one target. Hence some
            # currently strict defining inequality MUST become equality.
            choices=[eq(f,0) for f,x,y in zip(walls,a[:-1]+g[:-1],a[1:]+g[1:]) if x>y]
            for j in range(6):
                if b[j]>b[j+1]:
                    off=int(j==i)-int(j+1==i)
                    if B[j]!=B[j+1] and off>=1:
                        choices.append(eq(sub(B[j],B[j+1]),off))
            for u,f in singleton_forms[i]:
                if a[u]+mu[i]-g[u+i]>1:choices.append(eq(f,1))
            cut=dis(choices)
            assert cut not in cuts
            cuts.add(cut);stats["nonrigid_parent_cuts"]+=1
        if counts==[1,1,1]:
            mix=[3*x-int(j in corners) for j,x in enumerate(mu)]
            G=lr([3*x for x in a],mix,[3*x for x in g],100)
            print("SURVIVOR alpha,gamma,pqr",fmt(m),"G (cap 100)",G,flush=True)
            if G>=2:
                A8=[x+1 for x in a]+[0];V8=[x+1 for x in g]+[1];B8=mu+[0]
                print("full F(1),F(2),F(3)",[lr([k*x for x in A8],[k*x for x in B8],[k*x for x in V8],10**8) for k in (1,2,3)])
            return
        if stats["valid_models"]%50==0:
            print("progress",stats,"activeHorn",len(active),flush=True)
    print("TIME LIMIT",stats,"activeHorn",len(active),"cuts",len(cuts),flush=True)
scan()
```
