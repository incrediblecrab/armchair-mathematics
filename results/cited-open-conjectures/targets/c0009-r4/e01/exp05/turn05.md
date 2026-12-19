```python
import ctypes
import ctypes.util
import functools
import itertools
import re
import time
from collections import Counter
from pysat.solvers import Solver

start = time.monotonic()
deadline = start + 245
pent = [0, 30, 5, 10, 29]
def blue(i, j):
    return (pent[i] ^ pent[j]).bit_count() == 4
assert all(blue(i,j) == ((i-j)%5 in (1,4)) for i in range(5) for j in range(5))

# Use exact unbounded integer arithmetic if locally available. Otherwise
# bit-blast exactly with the declared parameter bound; no numeric MILP.
lib = ctypes.util.find_library("z3")
Z = ctypes.CDLL(lib) if lib else None
if Z:
    vp, cs = ctypes.c_void_p, ctypes.c_char_p
    def bind(name, args, result):
        f = getattr(Z, name)
        f.argtypes, f.restype = args, result
        return f
    cfg = bind("Z3_mk_config", [], vp)
    ctx = bind("Z3_mk_context", [vp], vp)
    delcfg = bind("Z3_del_config", [vp], None)
    delctx = bind("Z3_del_context", [vp], None)
    ev = bind("Z3_eval_smtlib2_string", [vp, cs], cs)
print("parameter domain:", "all integers m>=1" if Z else "1<=m<=31", flush=True)

class Aff(tuple):
    def __add__(a,b):
        if isinstance(b,int):
            return Aff((a[0]+b,)+a[1:])
        return Aff(x+y for x,y in zip(a,b))
    __radd__ = __add__
    def __neg__(a): return Aff(-x for x in a)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b

class Problem:
    def __init__(s,r,cap,ms=200):
        s.r, s.cap = r,cap
        s.zero = Aff((0,)*(r+1))
        s.v = [Aff((0,)+tuple(int(i==j) for j in range(r))) for i in range(r)]
        s.cache = {}
        if Z:
            c=cfg(); s.c=ctx(c); delcfg(c)
            s.pending=[f"(set-option :timeout {ms})"]+[f"(declare-const x{i} Int)" for i in range(r)]
            s.T,s.F="true","false"
            for i in range(r):
                s.pending.append(f"(assert (>= x{i} 0))")
        else:
            s.sat=Solver(name="cadical195")
            s.top=1; s.T,s.F=1,-1
            s.sat.add_clause([1])
            s.bits=[[s.fresh() for _ in range(cap.bit_length())] for i in range(r)]
            for v in s.v: s.add(s.ge(cap-v))
    def fresh(s):
        s.top+=1
        return s.top
    def neg(s,a):
        if a==s.T: return s.F
        if a==s.F: return s.T
        return f"(not {a})" if Z else -a
    def op(s,kind,args):
        ident,stop=(s.T,s.F) if kind=="and" else (s.F,s.T)
        v=list(dict.fromkeys(x for x in args if x!=ident))
        if stop in v: return stop
        if not v: return ident
        if len(v)==1: return v[0]
        if Z: return "("+kind+" "+" ".join(v)+")"
        if kind=="or": return -s.op("and",[-x for x in v])
        z=s.fresh()
        for x in v: s.sat.add_clause([-z,x])
        s.sat.add_clause([z]+[-x for x in v])
        return z
    def AND(s,*x): return s.op("and",x)
    def OR(s,*x): return s.op("or",x)
    def xor(s,a,b):
        if a==b: return s.F
        if a==-b: return s.T
        return s.OR(s.AND(a,-b),s.AND(-a,b))
    def addbits(s,a,b):
        out=[]; c=s.F
        for x,y in itertools.zip_longest(a,b,fillvalue=s.F):
            t=s.xor(x,y); out.append(s.xor(t,c))
            c=s.OR(s.AND(x,y),s.AND(t,c))
        if c!=s.F: out.append(c)
        return out
    def ge(s,a):
        if isinstance(a,int): return s.T if a>=0 else s.F
        if a in s.cache: return s.cache[a]
        if not any(a[1:]): return s.T if a[0]>=0 else s.F
        if Z:
            def num(n): return str(n) if n>=0 else f"(- {-n})"
            terms=[num(a[0])] if a[0] else []
            for j,c in enumerate(a[1:]):
                if c: terms.append(f"x{j}" if c==1 else f"(* {num(c)} x{j})")
            e=terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
            z=f"(>= {e} 0)"
        else:
            def side(sign):
                b=max(0,sign*a[0])
                out=[s.T if (b>>i)&1 else s.F for i in range(b.bit_length())]
                for i,c in enumerate(a[1:]):
                    n=max(0,sign*c)
                    for j in range(n.bit_length()):
                        if (n>>j)&1: out=s.addbits(out,[s.F]*j+s.bits[i])
                return out
            l,r=side(1),side(-1)
            z=s.T
            for x,y in itertools.zip_longest(l,r,fillvalue=s.F):
                z=s.OR(s.AND(x,-y),s.AND(-s.xor(x,y),z))
        s.cache[a]=z
        return z
    def add(s,a):
        if Z: s.pending.append("(assert "+a+")")
        else: s.sat.add_clause([a])
    def solve(s):
        if Z:
            out=ev(s.c,("\n".join(s.pending)+"\n(check-sat)").encode()).decode().strip()
            s.pending.clear()
            if out=="unsat": return False
            if out=="unknown": return None
            assert out=="sat",out
            names=" ".join(f"x{i}" for i in range(s.r))
            vals=ev(s.c,f"(get-value ({names}))".encode()).decode()
            a={int(i):int(x) for i,x in re.findall(r"\(x(\d+)\s+(\d+)\)",vals)}
            return [a[i] for i in range(s.r)]
        s.sat.conf_budget(18000)
        ans=s.sat.solve_limited()
        if ans is not True: return ans
        v=set(s.sat.get_model())
        return [sum((1<<j) for j,t in enumerate(row) if t in v) for row in s.bits]
    def close(s):
        if Z: delctx(s.c)
        else: s.sat.delete()

# For selected run counts e, the occupied ranks in run i are
# [p[i],p[i+1]-1]. A blue pair must miss both adjacent rank sums:
# {k-1,k} for identity or {k-2,k-1} for reflection.
def path_expr(S,word,w,e,k,o):
    p=[0]
    for v in e: p.append(p[-1]+v)
    cond=[S.ge(p[-1]-k),S.ge(k-p[-1])]
    for v,h in zip(e,w): cond.extend([S.ge(v),S.ge(h-v)])
    for i,j in itertools.combinations(range(len(w)),2):
        if blue(word[i],word[j]):
            cond.append(S.OR(S.ge(-e[i]),S.ge(-e[j]),
                        S.ge(k+o-p[i+1]-p[j+1]),S.ge(p[i]+p[j]-k-o-1)))
    return S.AND(*cond)

def ranktest(word,w,k,o):
    S=Problem(len(w)-1,k,1200)
    try:
        p=[0]+S.v+[k]
        e=[b-a for a,b in zip(p,p[1:])]
        S.add(path_expr(S,word,w,e,k,o))
        a=S.solve()
        if not isinstance(a,list): return a
        pp=[0]+a+[k]; z=[b-a for a,b in zip(pp,pp[1:])]
        assert sum(z)==k and all(0<=t<=h for t,h in zip(z,w))
        for i,j in itertools.combinations(range(len(w)),2):
            if z[i] and z[j] and blue(word[i],word[j]):
                assert pp[i+1]+pp[j+1]<=k+o or pp[i]+pp[j]>=k+o+1
        return z
    finally: S.close()

def literal(word,w,k,o):
    z=[x for x,h in zip(word,w) for _ in range(h)]
    t=[i//2 if i%2==0 else k-1-i//2 for i in range(k)]
    if o==-1: t=[k-1-x for x in t]
    return any(all(not blue(z[s[i]],z[s[j]]) for i,j in zip(t,t[1:]))
               for s in itertools.combinations(range(len(z)),k))

small=(0,2,1,3,4,0,3,1,4,2)
for k in (3,6,8,9):
    for o in (0,-1):
        a=ranktest(small,[1]*10,k,o)
        assert a is not None and isinstance(a,list)==literal(small,[1]*10,k,o)

for odd in (0,1):
    m=1000003
    total=[m+int(odd and i<2) for i in range(5)]
    h=[m//2,0,m-1,(m+1)//2,1]
    word=(0,1,3,2,4,1,4,0,2,3)
    w=[h[i] for i in word[:5]]+[total[i]-h[i] for i in word[5:]]
    k=2*m+odd+1
    print("large rank test N,k,widths",sum(w),k,w,
          "identity/reflection selected counts",[ranktest(word,w,k,o) for o in (0,-1)],flush=True)

# Any C5 blow-up that could violate the conjecture has one of only
# two profiles at the threshold: the five red pair totals are <= L
# and sum to 2N, so their combined slack is 0 or 1.
# Search symbolically for avoiding widths, not just for individual words.
Qs=[(i,(i+2)%5) for i in range(5)]
def template(word,odd):
    two=len(word)==10
    S=Problem(6 if two else 1,31,190)
    try:
        m=S.v[0]; W=[m+int(odd and j<2) for j in range(5)]
        H=S.v[1:] if two else W
        S.add(S.ge(m-1))
        for i in range(5): S.add(S.ge(W[i]-H[i]))
        w=[H[i] for i in word[:5]]+[W[i]-H[i] for i in word[5:]]
        k=m+m+odd+1
        # First exclude widths admitting a saturated red pair Q plus one
        # outsider. This necessary test does not split on any unknown width.
        for Q in Qs:
            if odd and sum(i<2 for i in Q)!=1: continue
            p=[0]
            for i,x in enumerate(word): p.append(p[-1]+(w[i] if x in Q else 0))
            for r,x in enumerate(word):
                if x in Q or all(blue(x,y) for y in Q): continue
                for o in (0,-1):
                    blocks=[S.ge(-w[r])]
                    for j,y in enumerate(word):
                        if y in Q and blue(x,y):
                            u=k+o-int(j>r)-p[r]
                            blocks.append(S.AND(S.ge(w[j]-1),S.ge(u-p[j]),S.ge(p[j+1]-u)))
                    S.add(S.OR(*blocks))
        for iteration in range(15):
            if time.monotonic()>deadline: return "budget",iteration
            model=S.solve()
            if model is False: return "excluded",iteration
            if model is None: return "unknown",iteration
            M=model[0]; T=[M+int(odd and j<2) for j in range(5)]
            h=model[1:] if two else T
            widths=[h[i] for i in word[:5]]+[T[i]-h[i] for i in word[5:]]
            K=2*M+odd+1
            failed=0
            for o in (0,-1):
                e=ranktest(word,widths,K,o)
                if e is False: failed+=1
                if isinstance(e,list): break
            else:
                if failed!=2: return "unknown",iteration
                print("COUNTEREXAMPLE N,L_bound,a,mask runs",sum(widths),K-1,K,
                      [(pent[x],v) for x,v in zip(word,widths) if v],flush=True)
                return "counterexample",iteration
            # Lift this exact embedding to a parametric obstruction:
            # use full width minus the observed deficit on Q, constant
            # selected counts elsewhere. Assert absence of each such path.
            for Q in Qs:
                E=[w[i]-(widths[i]-e[i]) if x in Q else e[i] for i,x in enumerate(word)]
                S.add(S.neg(path_expr(S,word,w,E,k,o)))
        return "iteration limit",15
    finally: S.close()

perms=list(itertools.permutations(range(5)))
def reps(odd,two):
    G=[tuple((s*i+b)%5 for i in range(5)) for s in (-1,1) for b in range(5)]
    if odd: G=[g for g in G if {g[0],g[1]}=={0,1}]
    done=set(); out=[]
    for p in perms:
        for q in (perms if two else [()]):
            w=p+q
            if w in done: continue
            out.append(w)
            for g in G:
                t=tuple(g[i] for i in w)
                done.update((t,t[::-1]))
    return out

for two in (False,True):
    jobs=[reps(o,two) for o in (0,1)]
    print("templates", "two-pass" if two else "one-pass",list(map(len,jobs)),flush=True)
    stats=[Counter(),Counter()]
    seq=sorted((i/len(group),odd,i,word) for odd,group in enumerate(jobs)
               for i,word in enumerate(group))
    stop=False
    for _,odd,i,word in seq:
        if time.monotonic()>=deadline: break
        res,it=template(word,odd)
        stats[odd][res]+=1
        if i==0 or res=="counterexample":
            print("template result",odd,word,res,"embedding-cut rounds",it,flush=True)
        if res=="counterexample": stop=True; break
    print("coverage by parity",list(map(dict,stats)),"elapsed",round(time.monotonic()-start,1),flush=True)
    if stop: break
```
