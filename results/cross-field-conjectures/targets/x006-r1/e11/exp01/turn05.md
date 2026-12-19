```python
from itertools import product
from functools import cache
from collections import Counter
import base64, zlib, hashlib, ctypes as ct, ctypes.util, time

packed = 'c-j@u(Gr6o3`9|KK}AsV1RZp$|NocWIvggf5G7bJGb~!N#a7!a+iu0G9d=qXw{F8eHtn+8zV_HlFhV3G!a`UH8(}9DLM0r8lh6pxzb)#Ft=NVYtYQsw{!fGrDmXEc5-F2*QXy5+K{`o|<Sd1yvNRTFt*lPY<b!;Y8`;?#yHhkeRby}*v`(9N#|N(BqIbIHoBq&W#$eoxm(PbenGf^jy0~8Mo9~zB;eBJUO{#bd>69j_7g=SO;?ZoCO^Q@$q8w#tjcV;T?bXetipP|8DN^N>Cd#wwtU9aKH<HdRl9gxWS$XjudoNO@iN}8ZU9sPH?9UUs?l49bk3-qedd?;ur`}JkFP*vGH|Y+Z^h2K1Rg>}`BE1uq'
raw=zlib.decompress(base64.b85decode(packed))
it=iter(raw)
words=[tuple(next(it) for _ in range(k)) for k in it]
assert len(words)==len(set(words))==168 and words[0]==()
cols=[(s*x,s*y,s,s) for s in (1,-1) for x,y in product((0,1,2,5),repeat=2)]
print("Seed byte-stream SHA256:",hashlib.sha256(raw).hexdigest(),flush=True)

def le(v,w):
    return all(x<=y for x,y in zip(v,w))
def minimal(V):
    out=[]
    for z in sorted(set(V),key=lambda z:(sum(z),z)):
        if not any(le(y,z) for y in out):
            out.append(z)
    return tuple(out)

# Replay using only the two sorted pool deficits for coverage; also replay
# each concrete word separately using the original definition on labeled masks.
@cache
def step(F,c):
    out=[]
    for a,b,d,q,e,h in F:
        for j in range(3):
            s=cols[c][2]
            P=[a+s,b+s]
            if j==2: P[int(s>0)]-=4*s
            if max(P)>4: continue
            z=sorted(P)
            for i,(D,Q) in enumerate(((d,q),(e,h))):
                u=cols[c][i]
                D1=D+u*(1-4*(i==j))
                R1=max((D-Q)//4,0,-u if j==i else u)
                if D1>4*R1: break
                z.extend((D1,D1-4*R1))
            else: out.append(tuple(z))
    return minimal(out)
@cache
def red(w):
    return step(red(w[:-1]),w[-1]) if w else ((0,)*6,)
@cache
def attains(f,z):
    return any(le(y,z) for y in f)

refs=[red(w) for w in words]
nw=0
for f in refs:
    for c in range(32):
        succ=step(f,c)
        target=next(g for g in refs if all(attains(succ,z) for z in g))
        nw+=len(target)
print("Closed reference transitions / target-state witnesses:",168*32,nw,flush=True)

@cache
def paths(k):
    return tuple(tuple(sum(1<<j for j in range(k) if a[j]==i) for i in range(4))
                 for a in product(range(4),repeat=k))
def labeled(w):
    rows=[]
    for i in range(4):
        row={}
        for mask in range(1<<len(w)):
            total=own=repair=0
            for j,c in enumerate(w):
                v=cols[c][i]; mine=bool(mask&(1<<j))
                total+=v; own+=v*mine
                repair=max(repair,-v if mine else v)
                if total-4*own>4*repair: break
            else:
                d=total-4*own; row[mask]=(d,d-4*repair)
        rows.append(row)
    return minimal(sum((rows[i][m] for i,m in enumerate(ms)),())
                   for ms in paths(len(w)) if all(m in rows[i] for i,m in enumerate(ms)))

def pool(b):
    # With actual pool deficit <= b: if R=0 then D<=0, else R=1.
    options={(min(0,b),min(0,b)),(b,b-4)}
    return tuple(sorted(z for z in options if not any(z!=y and le(z,y) for y in options)))
def lift(f):
    return tuple(sorted({(((d,q),),((e,h),),pool(A),pool(B))
                         for a,b,d,q,e,h in f for A,B in ((a,b),(b,a))}))
fronts=[lift(f) for f in refs]
nlab=0
for w,F in zip(words,fronts):
    lab=labeled(w); nlab+=len(lab)
    for st in F:
        assert any(all(any(le(z[2*i:2*i+2],pair) for pair in options)
                       for i,options in enumerate(st)) for z in lab)
print("Labeled minimal states independently replayed:",nlab,flush=True)

@cache
def cap(options):
    return max(b for b in range(5) if all(b*d+(4-b)*q<=0 for d,q in options))
caps=[{tuple(sorted(map(cap,st))) for st in F} for F in fronts]
@cache
def needs(k,g):
    good=(1<<g)-1
    return set(tuple(sorted((good&~m).bit_count()+3*(m&~good).bit_count() for m in ms))
               for ms in paths(k))
@cache
def uniform(v,k,g):
    return any(le(n,v) for n in needs(k,g))

lib=ct.CDLL(ctypes.util.find_library("z3"))
def fn(n,r,*ts):
    f=getattr(lib,"Z3_"+n); f.restype=r; f.argtypes=list(ts); return f
P=ct.c_void_p; S=ct.c_char_p
newcfg=fn("mk_config",P); delcfg=fn("del_config",None,P)
newctx=fn("mk_context",P,P); delctx=fn("del_context",None,P)
eval_=fn("eval_smtlib2_string",S,P,S)
def nstr(v):
    return str(v) if v>=0 else f"(- {-v})"
def group(op,terms):
    if len(terms)==1: return terms[0]
    return "("+op+" "+" ".join(terms)+")"

def query(F,sign):
    k=len(sign)
    events={}; defs=[]
    @cache
    def failures(i,options,m):
        out=set()
        coeff=[s*(1-4*((m>>t)&1)) for t,s in enumerate(sign)]
        for t in range(k):
            if coeff[t]<0: continue
            cs=tuple(coeff[:t+1])
            eligible=[j for j,h in enumerate(cs) if h>0]
            p=sum(cs[j] for j in eligible)
            for D,Q in options:
                # The unfavorable increment is <=p times the largest new
                # repair. If this implies fairness identically, omit the event.
                if p<=4 and p*D+(4-p)*Q<=0: continue
                key=i,cs,D,Q
                if key not in events:
                    idx=len(events); events[key]=idx
                    def gt(cc,b):
                        terms=[nstr(b)] if b else []
                        for j,h in enumerate(cc):
                            x=f"x{i}_{j}"
                            if h: terms.append(x if h==1 else f"(* {nstr(h)} {x})")
                        return "(> "+(group("+",terms) if terms else "0")+" 0)"
                    terms=[gt(cs,Q)]
                    for j in eligible:
                        cc=list(cs); cc[j]-=4
                        terms.append(gt(cc,D))
                    defs.append(f"(define-fun e{idx} () Bool "+group("and",terms)+")")
                out.add(events[key])
        return frozenset(out)

    clauses=set()
    for st in F:
        for ms in paths(k):
            clause=frozenset.union(*(failures(i,st[i],m) for i,m in enumerate(ms)))
            if not clause: return "uniform",0,""
            clauses.add(tuple(sorted(clause)))
    clauses=sorted(clauses,key=lambda c:(len(c),c))
    cfg=newcfg(); ctx=newctx(cfg); delcfg(cfg)
    try:
        vs=[f"x{i}_{j}" for i in range(4) for j in range(k)]
        init=["(set-logic QF_LRA)","(set-option :timeout 4000)"]
        init.extend(f"(declare-const {x} Real)(assert (>= {x} 0))" for x in vs)
        def ev(cmd):
            return eval_(ctx,cmd.encode()).decode().strip()
        assert ev("\n".join(init+defs))==""
        prev=0
        for num in sorted({min(len(clauses),v) for v in (16,64,256,1024,len(clauses))}):
            batch=["(assert "+group("or",["e"+str(e) for e in c])+")" for c in clauses[prev:num]]
            ans=ev("\n".join(batch+["(check-sat)"]))
            if ans=="unsat": return ans,num,""
            if ans!="sat": return ans,num,ev("(get-info :reason-unknown)")
            prev=num
        return "sat",len(clauses),ev("(get-value ("+" ".join(vs)+"))").replace("\n"," ")
    finally:
        delctx(ctx)

# Independent of the rank-cone classification: send EVERY non-uniform
# seed/sign pair to exact LRA, not just the previously reported hard IDs.
total=Counter(); weird=[]; largest=0; clock=time.monotonic()
for k in range(1,5):
    for sign in product((1,-1),repeat=k):
        g=sign.count(1); cnt=Counter()
        for i,F in enumerate(fronts):
            if any(uniform(v,k,g) for v in caps[i]):
                ans="uniform"
            else:
                ans,n,detail=query(F,sign)
                largest=max(largest,n)
                if ans not in ("uniform","unsat"):
                    weird.append((i,words[i],sign,ans,detail))
                    print("unresolved:",weird[-1],flush=True)
            cnt[ans]+=1
        total.update(cnt)
        print("".join("+" if s>0 else "-" for s in sign),dict(cnt),flush=True)
print("TOTAL",dict(total),"unresolved",len(weird),"max clauses needed",largest,
      "seconds",round(time.monotonic()-clock,1),flush=True)
```
