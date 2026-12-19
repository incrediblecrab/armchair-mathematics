```python
import ctypes as ct
import ctypes.util
import itertools
import time
from collections import Counter

# Look for a limitation of induction, not for a purported counterexample:
# can an admissible k>=4 state fail EVERY single complementary-column peel?
# If so, its actual endpoint LP still has to be tested.
z=ct.CDLL(ctypes.util.find_library("z3"))
def bind(name,ret,*args):
    f=getattr(z,name); f.restype=ret; f.argtypes=list(args); return f
ptr=ct.c_void_p
mkcfg=bind("Z3_mk_config",ptr)
mkctx=bind("Z3_mk_context",ptr,ptr)
delctx=bind("Z3_del_context",None,ptr)
delcfg=bind("Z3_del_config",None,ptr)
evals=bind("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def solve(text):
    cfg=mkcfg(); ctx=mkctx(cfg)
    try:
        out=evals(ctx,text.encode()).decode().strip()
        if out=="sat":
            return out,evals(ctx,b"(get-value (k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14))").decode()
        return out,None
    finally:
        delctx(ctx);delcfg(cfg)

E=[(i,(i+1)%5) for i in range(5)]+[(i,a) for a in (5,6) for i in range(5)]
ei={tuple(sorted(e)):i for i,e in enumerate(E)}
cuts={sum(1<<j for j,(u,v) in enumerate(E) if (s>>u^s>>v)&1) for s in range(64)}
C=set()
for h in range(3,8):
    for S in itertools.combinations(range(7),h):
        for p in itertools.permutations(S[1:]):
            if p[0]>p[-1]:continue
            t=(S[0],)+p
            es=[tuple(sorted((t[j-1],t[j]))) for j in range(h)]
            if all(e in ei for e in es):C.add(sum(1<<ei[e] for e in es))
assert len(C)==151

def unpeelable(o,kmin,timeout):
    B=[]
    for b in sorted((o^d for d in cuts),key=int.bit_count):
        if not any((d&b)==d for d in B):B.append(b)
    if 0 in B:return "unsat",None
    # L_i = 2 - o_i + 2a_i. The cycle slack t_C is half the excess over 2k+3.
    # After subtracting 2 on B and decreasing k by 1, t'_C=t_C+1-|C cap B|.
    # Only cycles meeting B at least three times can block an otherwise legal peel.
    oc=sorted(c for c in C if (o&c).bit_count()%2)
    s=["(set-logic QF_LIA)",f"(set-option :timeout {timeout})","(declare-const k Int)",
       f"(assert (>= k {kmin}))"]
    for i in range(15):
        s += [f"(declare-const a{i} Int)", f"(assert (>= a{i} 0))",
              f"(assert (<= a{i} (+ k {((o>>i)&1)-1})))"]
    for j,c in enumerate(oc):
        h=2*c.bit_count()-(o&c).bit_count()
        terms=" ".join(f"a{i}" for i in range(15) if c>>i&1)
        s += [f"(define-fun t{j} () Int (- (+ {terms} {(h-3)//2}) k))",
              f"(assert (>= t{j} 0))"]
    for b in B:
        why=[f"(= a{i} 0)" for i in range(15) if b>>i&1]
        why += [f"(<= t{j} {r-2})" for j,c in enumerate(oc) if (r:=(b&c).bit_count())>=3]
        s.append("(assert (or "+" ".join(why)+"))")
    return solve("\n".join(s+["(check-sat)"]))

# Try a deterministic mix of high- and low-frustration templates.
import random,re
rng=random.Random(652491)
samples=[32767,31,1023,32736,32735,32764]+rng.sample(range(1,32767),20)
for kmin in (4,8):
    hist=Counter();examples=[]
    start=time.monotonic()
    for o in samples:
        status,model=unpeelable(o,kmin,1800)
        hist[status]+=1
        if status=="sat":
            vals={n:int(v) for n,v in re.findall(r"\((k|a\d+) (\d+)\)",model)}
            k=vals["k"]
            L=[2-(o>>i&1)+2*vals[f"a{i}"] for i in range(15)]
            oc=[c for c in C if (o&c).bit_count()%2]
            g=min(sum(l for i,l in enumerate(L) if c>>i&1) for c in oc)
            assert g>=2*k+3
            def valid_peel(b):
                return (all(l>=4-(o>>i&1) for i,l in enumerate(L) if b>>i&1)
                        and all(sum(l for i,l in enumerate(L) if c>>i&1)-2*(b&c).bit_count()>=2*k+1 for c in oc))
            assert not any(valid_peel(o^d) for d in cuts)
            if len(examples)<3:examples.append((o,k,g,L))
    print("minimum k",kmin,"statuses",dict(hist),"verified unpeelables",examples,
          "seconds",round(time.monotonic()-start,2),flush=True)
```
