```python
from ctypes import *
from ctypes.util import find_library
from itertools import permutations, combinations, product
from collections import Counter
import time

# Period four, whole parameter cone: a=2+u+v, b=1+v.
n = 4
pairs = list(combinations(range(n), 2))
masks = range(1, 15)
base = (11,-3,8,-6)
rays = ((1,0,0,-1),(1,-1,1,-1))
pis = list(permutations(range(1,5)))
I = {A:[i for i in range(4) if (A>>i)&1] for A in masks}
caps = {pi:{} for pi in pis}
for p,r in product(range(1,5),repeat=2):
    entries = sorted([((base[i]-r)//4+int(i<p),rays[0][i],rays[1][i])
                      for i in range(4)],reverse=True)
    assert all(all(x>=y for x,y in zip(s,t)) for s,t in zip(entries,entries[1:]))
    for pi in pis:
        for A,ix in I.items():
            f = list(map(sum,zip(*entries[:len(ix)])))
            f[0] -= sum(int(i<p)-int(pi[i]<r) for i in ix)
            f = tuple(f)
            old = caps[pi].get(A,f)
            assert old[1:]==f[1:]
            caps[pi][A] = min(old,f)
L = [0,0,0]
for i,j in pairs:
    v = ((base[j]-base[i])//4, rays[0][j]-rays[0][i], rays[1][j]-rays[1][i])
    assert min(v)>=0 or max(v)<=0
    L = [a+abs(b) for a,b in zip(L,v)]

def num(n):
    return str(n) if n>=0 else "(- %d)"%(-n)
def plus(*ss):
    ss = [s for s in ss if s!="0"]
    return "0" if not ss else ss[0] if len(ss)==1 else "(+ %s)"%" ".join(ss)
def aff(v):
    c,u,vv = v
    return plus(num(c),*(s if d==1 else "(* %s %s)"%(num(d),s)
                        for d,s in ((u,"u"),(vv,"v")) if d))
def le(a,b): return "(<= %s %s)"%(a,b)
def lt(a,b): return "(< %s %s)"%(a,b)
def ass(s): return "(assert %s)\n"%s
def decl(s): return "(declare-const %s Int)\n"%s
def sw(pi,i,j):
    p = list(pi)
    p[i],p[j]=p[j],p[i]
    return tuple(p)
def sums(h):
    return {A:plus(*(h[i] for i in ix)) for A,ix in I.items()}
def domain(pi,H):
    return "".join(ass(le(H[A],aff(caps[pi][A]))) for A in masks)
def width_bounds(pi,H,pair):
    i,j = pair
    c = caps[sw(pi,i,j)]
    return [["(- %s %s)"%(aff(c[A]),H[A^(1<<i)^(1<<j)])
             for A in masks if d in I[A] and e not in I[A]]
            for d,e in ((i,j),(j,i))]
def degree_constraints(pi,H,prefix,at_least):
    # For q>0, existential lower estimates of the minima suffice.
    # For q=0, use upper estimates instead; d>=ell(w) by Deodhar.
    # The unclipped widths are nonnegative: at unchanged heights a
    # residue swap decreases caps on at most one side, by at most 1.
    ss, names = "", []
    for z,pair in enumerate(pairs):
        for d,bs in enumerate(width_bounds(pi,H,pair)):
            t = prefix+str(2*z+d)
            names.append(t)
            ss += decl(t)
            if at_least:
                ss += "".join(ass(le(t,b)) for b in bs)
            else:
                ss += ass("(or %s)"%" ".join(le(b,t) for b in bs))
    deg = plus("6",*names)
    return ss + ass(lt(aff(L),deg) if at_least else le(deg,aff(L)))

z = CDLL(find_library("z3"))
def bind(name,ret,*args):
    f = getattr(z,"Z3_"+name)
    f.restype,f.argtypes = ret,list(args)
    return f
P,S = c_void_p,c_char_p
mkcfg = bind("mk_config",P)
mkctx = bind("mk_context",P,P)
delctx = bind("del_context",None,P)
delcfg = bind("del_config",None,P)
evals = bind("eval_smtlib2_string",S,P,S)
def run(ctx,s):
    res = evals(ctx,s.encode()).decode().strip()
    if "error" in res:
        raise RuntimeError(res)
    return res

h = ["h%d"%i for i in range(4)]
H = sums(h)
counts = Counter()
unknown = []
start = time.monotonic()
print("period 4 symbolic test; length coefficients for 1,u,v:",L,flush=True)
for pi in pis:
    cfg = mkcfg()
    ctx = mkctx(cfg)
    delcfg(cfg)
    src = ("(set-logic QF_LIA)\n(set-option :timeout 1450)\n"+
           "".join(decl(s) for s in ["u","v","k"]+h)+
           ass(le("0","u"))+ass(le("0","v"))+ass("(= %s 0)"%plus(*h))+
           domain(pi,H)+
           "".join(ass((le if pi[i]>pi[i+1] else lt)(h[i+1],h[i])) for i in [0,2])+
           degree_constraints(pi,H,"s",False))
    run(ctx,src)
    for i,j in pairs:
        tau = sw(pi,i,j)
        f = h.copy()
        f[i],f[j] = plus(h[j],"k"),"(- %s k)"%h[i]
        F = sums(f)
        # Compares the entries of x at positions i+1 and j+1+4k.
        vi = plus(str(pi[i]),"(* 4 %s)"%h[i])
        vjk = plus(str(pi[j]),"(* 4 %s)"%f[i])
        up = "(or (and (>= k 0) %s) (and (< k 0) %s))"%(lt(vi,vjk),lt(vjk,vi))
        res = run(ctx,"(push 1)\n"+domain(tau,F)+ass(up)+
                  degree_constraints(tau,F,"d",True)+"(check-sat)")
        counts[res]+=1
        if res=="sat":
            print("positive upward edge from a zero maximal source",pi,(i+1,j+1),
                  run(ctx,"(get-value (u v h0 h1 h2 h3 k))"),flush=True)
        if res=="unknown":
            unknown.append((pi,(i+1,j+1)))
        run(ctx,"(pop 1)")
    delctx(ctx)
    if sum(counts.values())%36==0:
        print("completed",sum(counts.values()),dict(counts),"seconds",round(time.monotonic()-start),flush=True)
print("totals",dict(counts),"unknown examples",unknown[:12],flush=True)
```
