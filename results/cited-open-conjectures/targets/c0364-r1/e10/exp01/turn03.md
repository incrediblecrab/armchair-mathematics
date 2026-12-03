```python
import ctypes as C, ctypes.util, re, time
from itertools import combinations, islice
from collections import Counter

def tableaux(L,M,N):
    n=len(L)
    if sum(L)+sum(M)!=sum(N) or any(x>y for x,y in zip(L,N)):
        return
    G=[[0]*v for v in N]
    cells=[(i,j) for i in range(n) for j in range(N[i]-1,L[i]-1,-1)]
    used=[0]*n
    def fill(t):
        if t==len(cells):
            yield tuple(tuple(row[l:]) for row,l in zip(G,L)); return
        i,j=cells[t]
        low=1+(G[i-1][j] if i else 0)
        high=G[i][j+1] if j+1<N[i] else i+1
        for v in range(low,min(high,i+1)+1):
            k=v-1
            if used[k]==M[k] or (k and used[k]==used[k-1]): continue
            used[k]+=1; G[i][j]=v
            yield from fill(t+1)
            used[k]-=1; G[i][j]=0
    yield from fill(0)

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
def arr(i,j):
    return f"a{i}{j}" if 1<=j<=i<=8 else "0"
def parts(k): return [f"{k}{i}" for i in range(1,9)]
def H(t):
    i,j,k=t
    return minus(plus([f"L{x+1}" for x in i]+[f"M{x+1}" for x in j]),plus(f"N{x+1}" for x in k))
def ar_slacks(A,L):
    d={}
    for i in range(1,9):
        for j in range(1,i+1):
            d[f"a{i}{j}"]=A(i,j)
            if i>=2:
                d[f"v{i}{j}"]=(L[i-2]+sum(A(i-1,t) for t in range(1,j))
                               -L[i-1]-sum(A(i,t) for t in range(1,j+1)))
            if 2<=j:
                d[f"w{i}{j}"]=sum(A(t,j-1) for t in range(j-1,i))-sum(A(t,j) for t in range(j,i+1))
    return d

# A square move preserves each individual row sum and each letter total.
# Its validity at any tableau is exactly a conjunction of lower slack bounds.
moves=[]
for i,k in combinations(range(4,9),2):
    for j,l in combinations(range(1,min(7,i)+1),2):
        for sign in (-1,1):
            change={(i,j):sign,(i,l):-sign,(k,j):-sign,(k,l):sign}
            d=ar_slacks(lambda s,t:change.get((s,t),0),(0,)*8)
            moves.append((change,tuple((s,-v) for s,v in d.items() if v<0)))

def experiment(p,q,r):
    cf=cfg(); c=ctx(cf); dcfg(cf)
    def run(text):
        ans=ev(c,text.encode()).decode().strip()
        if "(error " in ans: raise ValueError(ans[:1000])
        return ans
    code=["(set-option :timeout 10000)"]
    def decl(n): code.append(f"(declare-const {n} Int)")
    def define(n,x): code.append(f"(define-fun {n} () Int {x})")
    def ass(x): code.append(f"(assert {x})")
    def ge(x,y): ass(f"(>= {x} {y})")
    def eq(x,y): ass(f"(= {x} {y})")
    for i in range(1,9):
        decl(f"L{i}")
        for j in range(1,i+1):
            decl(arr(i,j)); ge(arr(i,j),0)
    for i in range(1,9):
        define(f"M{i}",plus(arr(t,i) for t in range(i,9)))
        define(f"N{i}",plus([f"L{i}"]+[arr(i,t) for t in range(1,i+1)]))
    for k in "LMN":
        for i in range(1,8): ge(f"{k}{i}",f"{k}{i+1}")
    eq("L8",0); eq("M8",0)
    for k in "LM":
        ge(f"{k}1",5); eq(f"{k}1",f"{k}2"); eq(f"{k}2",f"{k}3")
    eq("N1","N2"); eq("a11","(- M1 1)"); eq("a21",0); eq("a22","a11")
    for i in range(3,9):
        eq(arr(i,1),int(i==p)); eq(arr(i,2),int(i==q))
        if i>r: eq(arr(i,3),0)
    ge(arr(r,3),1)
    for i in range(2,9):
        for j in range(1,i+1):
            define(f"v{i}{j}",minus(plus([f"L{i-1}"]+[arr(i-1,t) for t in range(1,j)]),
                                     plus([f"L{i}"]+[arr(i,t) for t in range(1,j+1)])))
            ge(f"v{i}{j}",0)
            if j>=2:
                define(f"w{i}{j}",minus(plus(arr(t,j-1) for t in range(j-1,i)),
                                         plus(arr(t,j) for t in range(j,i+1))))
                ge(f"w{i}{j}",0)
    for k in "LMN":
        define("cost"+k,plus(f"(ite (= {k}{i} {k}{j}) 1 0)" for i,j in combinations(range(1,9),2)))
        ge(9,"cost"+k)
    ge(13,"(+ costL costM costN)")
    for i in range(1,8):
        define(f"d{i}",minus(plus(f"{k}{t}" for k in "LM" for t in range(1,i+1)),
                             plus(f"N{t}" for t in range(1,i+1))))
        ge(f"d{i}",2 if 2<=i<=6 else 1)
    ass("(or "+" ".join(f"(>= d{i} 4)" for i in range(3,8))+")")
    for t in horn:
        if len(t[0]) in (1,7): ge(H(t),1)
    run("\n".join(code))
    def model():
        cuts=0
        while True:
            status=run("(check-sat)")
            if status!="sat": return status,None,cuts
            v=run("(get-value ("+" ".join(x for k in "LMN" for x in parts(k))+"))")
            u={k:int(a) for k,a in re.findall(r"\(([LMN]\d) (\d+)\)",v)}
            B=tuple(tuple(u[x] for x in parts(k)) for k in "LMN")
            bad=[t for t in horn if sum(B[0][x] for x in t[0])+sum(B[1][x] for x in t[1])<=sum(B[2][x] for x in t[2])]
            if not bad: return status,B,cuts
            cuts+=len(bad)
            run("\n".join(f"(assert (>= {H(t)} 1))" for t in bad))
    def summarize(B):
        h=Counter()
        for T in tableaux(*B):
            u=next(i for i,row in enumerate(T[2:],3) if 1 in row)
            v=next(i for i,row in enumerate(T[2:],3) if 2 in row)
            s=max(i for i,row in enumerate(T,1) if 3 in row)
            h[u,v,s]+=1
        assert h[p,q,r]
        return sum(h.values()),h[p,q,r]
    try:
        run("(push)(assert (= L1 5))(assert (= M1 5))")
        status,B,cuts=model()
        print("width5",(p,q,r),status,B,summarize(B) if B else "-",cuts,flush=True)
        run("(pop)")
        # An exact, width-independent exclusion if at most two available square
        # moves is UNSAT. Otherwise inspect the full fiber, not just the moves.
        allowed=[]
        for change,req in moves:
            if any(j<3 and i!=(p if j==1 else q) and v<0 for (i,j),v in change.items()): continue
            if any(j==3 and i>r and v<0 for (i,j),v in change.items()): continue
            allowed.append("(and "+" ".join(f"(>= {s} {v})" for s,v in req)+")")
        run("(assert ((_ at-most 2) "+" ".join(allowed)+"))")
        status,B,cuts=model()
        print("unbounded square test",(p,q,r),len(allowed),status,B,summarize(B) if B else "-",cuts,flush=True)
    finally:
        dctx(c)

for p,q in [(4,5),(5,6)]:
    for r in range(q+1,9):
        experiment(p,q,r)
```
