```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import base64, zlib, ctypes as ct, ctypes.util, time

packed = 'c-j@u(Gr6o3`9|KK}AsV1RZp$|NocWIvggf5G7bJGb~!N#a7!a+iu0G9d=qXw{F8eHtn+8zV_HlFhV3G!a`UH8(}9DLM0r8lh6pxzb)#Ft=NVYtYQsw{!fGrDmXEc5-F2*QXy5+K{`o|<Sd1yvNRTFt*lPY<b!;Y8`;?#yHhkeRby}*v`(9N#|N(BqIbIHoBq&W#$eoxm(PbenGf^jy0~8Mo9~zB;eBJUO{#bd>69j_7g=SO;?ZoCO^Q@$q8w#tjcV;T?bXetipP|8DN^N>Cd#wwtU9aKH<HdRl9gxWS$XjudoNO@iN}8ZU9sPH?9UUs?l49bk3-qedd?;ur`}JkFP*vGH|Y+Z^h2K1Rg>}`BE1uq'
it=iter(zlib.decompress(base64.b85decode(packed)))
W=[tuple(next(it) for _ in range(k)) for k in it]
C=[(s*x,s*y,s,s) for s in (1,-1) for x,y in product((0,1,2,5),repeat=2)]
def minimal(xs):
    ans=[]
    for z in sorted(set(xs),key=lambda z:(sum(z),z)):
        if not any(all(a<=b for a,b in zip(w,z)) for w in ans):
            ans.append(z)
    return tuple(ans)
def step(F,c):
    x,y,s,_=C[c]; out=[]
    for p,b,d,q,e,h in F:
        for j in range(3):
            a,B=p+s,b+s
            if j==2:
                if s>0: B-=4*s
                else: a-=4*s
            if max(a,B)>4: continue
            dx=x*(1-4*(j==0)); dy=y*(1-4*(j==1))
            Q=min(q+dx,d+dx-4*max(0,-x if j==0 else x))
            H=min(h+dy,e+dy-4*max(0,-y if j==1 else y))
            if max(Q,H)<=0:
                out.append((min(a,B),max(a,B),d+dx,Q,e+dy,H))
    return minimal(out)
@lru_cache(None)
def reduced(w):
    return step(reduced(w[:-1]),w[-1]) if w else ((0,)*6,)

# A covered unit-pool row with deficit bound b has either actual D<=0,
# or positive D<=b and R=1. These upper states dominate all possibilities
# in (D,Q); one suffix path must work for both alternatives.
def pool(b):
    if b<=0: return ((b,b),)
    if b>=4: return ((b,b-4),)
    return ((0,0),(b,b-4))
def lifted(w):
    return tuple(sorted({(((d,q),),((e,h),),pool(A),pool(B))
                         for a,b,d,q,e,h in reduced(w) for A,B in ((a,b),(b,a))}))
def capacity(pairs):
    return max(k for k in range(5) if all(k*d+(4-k)*q<=0 for d,q in pairs))
@lru_cache(None)
def allocations(k):
    return tuple(tuple(sum(1<<j for j in range(k) if a[j]==i) for i in range(4))
                 for a in product(range(4),repeat=k))

# Recover the entire list of unresolved three-chore rank-cone tests.
def hard3(front):
    caps=tuple(set(tuple(map(capacity,st)) for st in front))
    paths=[(v,m) for v in caps for m in allocations(3)]
    choices=[]
    for i in range(4):
        menus=[]
        for pi in permutations(range(3)):
            top=0; sets={0}
            for j in pi:
                top|=1<<j
                sets.update(top&((1<<t)-1) for t in (1,2,3))
            cost=[max(4*(S&m).bit_count()-S.bit_count() for S in sets) for m in range(8)]
            menus.append(sum(1<<j for j,(v,ms) in enumerate(paths) if cost[ms[i]]<=v[i]))
        choices.append(set(menus))
    return any(not (a&b&c&d) for a,b,c,d in product(*choices))

F=[lifted(w) for w in W]
hard=[i for i,f in enumerate(F) if hard3(f)]
print("hard IDs and seed words:",[(i,W[i]) for i in hard],flush=True)

lib=ct.CDLL(ctypes.util.find_library("z3"))
def fn(name,rt,*at):
    f=getattr(lib,"Z3_"+name); f.restype=rt; f.argtypes=list(at); return f
ptr=ct.c_void_p; text=ct.c_char_p
cfg_new=fn("mk_config",ptr); cfg_free=fn("del_config",None,ptr)
ctx_new=fn("mk_context",ptr,ptr); ctx_free=fn("del_context",None,ptr)
evaluate=fn("eval_smtlib2_string",text,ptr,text)
def smtn(n):
    return str(n) if n>=0 else f"(- {-n})"
def group(op,terms):
    if len(terms)==1: return terms[0]
    return "("+op+" "+" ".join(terms)+")"

def check(front,sign,timeout):
    k=len(sign)
    events={}; defs=[]
    @lru_cache(None)
    def row(i,pairs,m):
        out=set()
        for t in range(1,k+1):
            co=[s*(1-4*((m>>j)&1)) for j,s in enumerate(sign[:t])]
            if co[-1]<0: continue  # Fairness cannot first fail on an improving step.
            E=[j for j,c in enumerate(co) if c>0]
            p=sum(co[j] for j in E)
            for d,q in pairs:
                if p<=4 and p*d+(4-p)*q<=0: continue
                key=i,tuple(co),d,q
                if key not in events:
                    eid=len(events); events[key]=eid
                    def gt(coeff,const):
                        terms=[smtn(const)] if const else []
                        for j,h in enumerate(coeff):
                            if h:
                                x=f"x{i}_{j}"
                                terms.append(x if h==1 else f"(* {smtn(h)} {x})")
                        return "(> "+(group("+",terms) if terms else "0")+" 0)"
                    inequalities=[gt(co,q)]
                    for j in E:
                        cc=co.copy(); cc[j]-=4
                        inequalities.append(gt(cc,d))
                    defs.append(f"(define-fun e{eid} () Bool "+group("and",inequalities)+")")
                out.add(events[key])
        return frozenset(out)
    clauses=set()
    for st in front:
        for masks in allocations(k):
            cl=frozenset.union(*(row(i,st[i],m) for i,m in enumerate(masks)))
            if not cl: return "uniform",0,""
            clauses.add(tuple(sorted(cl)))
    order=sorted(clauses,key=lambda c:(len(c),c))
    cfg=cfg_new(); ctx=ctx_new(cfg); cfg_free(cfg)
    def ev(s):
        return evaluate(ctx,s.encode()).decode().strip()
    try:
        vs=[f"x{i}_{j}" for i in range(4) for j in range(k)]
        init=["(set-logic QF_LRA)",f"(set-option :timeout {timeout})"]
        init.extend(f"(declare-const {x} Real)(assert (>= {x} 0))" for x in vs)
        out=ev("\n".join(init+defs))
        assert not out,out
        prev=0
        for n in sorted(set(min(len(order),b) for b in (16,64,256,1024,len(order)))):
            batch=["(assert "+group("or",["e"+str(e) for e in c])+")" for c in order[prev:n]]
            ans=ev("\n".join(batch+["(check-sat)"]))
            if ans=="unsat": return ans,n,""
            if ans=="unknown": return ans,n,ev("(get-info :reason-unknown)")
            assert ans=="sat",ans
            prev=n
        return "sat",len(order),ev("(get-value ("+" ".join(vs)+"))").replace("\n"," ")
    finally:
        ctx_free(ctx)

start=time.monotonic()
patterns=["---","----","+---","-+--","--+-","---+"]
for pat in patterns:
    count=Counter(); exceptions=[]; sizes=[]
    for i in hard:
        ans,n,details=check(F[i],tuple(1 if j=="+" else -1 for j in pat),2200)
        count[ans]+=1; sizes.append(n)
        if ans not in ("uniform","unsat"):
            exceptions.append(i)
            if len(exceptions)<=2:
                print("lifted exception",pat,i,ans,details,flush=True)
        if time.monotonic()-start>265: break
    print(pat,dict(count),"exceptions",exceptions,"max clauses checked",max(sizes),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>265: break
```
