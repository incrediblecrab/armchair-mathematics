```python
from itertools import combinations
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from math import comb
from time import monotonic

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<j for j in range(8) if not x>>j&1 and rk(x|1<<j)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:[K for K in H if sub(r,K)] for r in R}
Ts=list(map(mask,[(1,2,3,4),(1,2,3,8),(2,3,4,5,8)]))
lib=CDLL(find_library("z3"))
def api(n,args,res):
    f=getattr(lib,n); f.argtypes=args; f.restype=res; return f
cfg=api("Z3_mk_config",[],c_void_p)
ctx=api("Z3_mk_context",[c_void_p],c_void_p)
dcfg=api("Z3_del_config",[c_void_p],None)
dctx=api("Z3_del_context",[c_void_p],None)
ev=api("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)
def solve(txt):
    c=cfg(); k=ctx(c); dcfg(c)
    try: return ev(k,txt.encode()).decode().strip()
    finally: dctx(k)
def plus(xs):
    xs=list(map(str,xs))
    return '0' if not xs else xs[0] if len(xs)==1 else '(+ '+' '.join(xs)+')'
def C(n,k):
    return (-1)**k*comb(k-n-1,k) if n<0 else comb(n,k) if n>=k else 0
def dec(n,t):return f'(declare-const {n} {t})'
def ass(s):return f'(assert {s})'
def eq(n,s):return ass(f'(= {n} {s})')
def le(s,t):return ass(f'(<= {s} {t})')
def z(x):return 'a' if x==E else f'z{x}' if rk(x)>=3 else '0'
common=['(set-option :timeout 3500)','(set-logic QF_LIRA)',dec('a','Int'),dec('h','Int')]
for x in R+H:
    common.extend([dec(z(x),'Int'),le(0,z(x)),le(z(x),'h')])
intervals=0
for A,B in combinations(F,2):
    if not sub(A,B):continue
    intervals+=1
    mid=[x for x in F if A<x<B and sub(A,x) and sub(x,B)]
    if not mid:common.append(le(z(A),z(B)));continue
    atoms=[j for j in mid if rk(j)==rk(A)+1]
    w={j:f'w{A}_{B}_{j}' for j in atoms}
    for v in w.values():common.extend([dec(v,'Real'),le(0,v)])
    common.append(eq(plus(w.values()),f'(- {z(B)} {z(A)})'))
    for x in mid:common.append(le(f'(- {z(x)} {z(A)})',plus(v for j,v in w.items() if sub(j,x))))
assert intervals==1326
# Each ite on an integral height selects an affine expression: this is
# mixed-integer linear arithmetic, including both sign tests simultaneously.
def select(x,vals):
    ans=vals[-1]
    for i in reversed(range(len(vals)-1)):ans=f'(ite (= {z(x)} {i}) {vals[i]} {ans})'
    return ans
def name(pre,x):return pre+str(x)
def define(v,expr):return [dec(v,'Int'),eq(v,expr)]
for K in H:
    common+=define(name('p',K),select(K,[str(t**4) for t in range(9)]))
    common+=define(name('q',K),select(K,[str(C(t,4)) for t in range(9)]))
for r in R:
    k=len(star[r]);tvar=name('t',r)
    common+=define(tvar,f'(- (+ a (* {k-1} {z(r)})) {plus(map(z,star[r]))})')
    common.extend([le(0,tvar),le(tvar,f'(- a {z(r)})')])
    common+=define(name('vline',r),select(r,[f'(- {(k-1)*t**4} (* {4*t**3} {tvar}))' for t in range(9)]))
    common+=define(name('qline',r),select(r,[f'(- {C(t,3)+(k-1)*C(t,4)} (* {C(t,3)} {tvar}))' for t in range(9)]))
pref='\n'.join(common)+'\n'
imax={(5,3):(1,1,1),(6,4):(4,4,4),(7,5):(10,10,10),(8,6):(20,20,20)}
start=monotonic();counts=Counter();bad=[]
for j,T in enumerate(Ts):
    ri=[r for r in R if sub(r,T)]
    hi=[K for K in H if K!=T and rk(K&T)==3]
    ss=[eq(z(T),'h')]
    for suffix,rs,ks in [('i',ri,hi),('o',[r for r in R if r not in ri],[K for K in H if K not in hi and K!=T])]:
        for pre,pt,line in [('vc','p','vline'),('qc','q','qline')]:
            ss+=define(pre+suffix,f'(- {plus(name(pt,K) for K in ks)} {plus(name(line,r) for r in rs)})')
    for a in range(9):
        for h in range(a+1):
            if (a,h) in ((7,4),(8,4)):continue
            e=a-h
            for internal in ((False,True) if (a,h)==(8,5) else (None,)):
                text=[eq('a',str(a)),eq('h',str(h))]
                text+=define('V',f'(- {a**4-h**4} vci vco)')
                text+=define('Q',f'(- {C(a-1,4)-C(h,4)} qci qco)')
                text += [le(1,'V'),le('Q','(- 1)')]
                if e==0:
                    # On the T-star b_K=c_{K&T}, t_r=0 internally; all
                    # exterior heights vanish. Both volume costs cancel separately.
                    text.extend([eq('vci','0'),eq('vco','0')]);case='gap zero'
                elif e==1:
                    # Exterior c,d<=1; Vandermonde leaves zero internal
                    # Euler cost even for a single increment of one.
                    text.extend([eq('qci','0'),eq('qco','0')]);case='gap one'
                elif (a,h) in imax:
                    text.extend([le('qci',imax[a,h][j]),eq('qco','0')]);case='gap two internal enumeration'
                elif (a,h)==(8,5):
                    if internal:text.append(ass('(or '+' '.join(f'(>= {z(r)} 3)' for r in ri)+')'))
                    else:text.extend(le(z(r),2) for r in ri)
                    text.extend([le('qci',((20,20,24) if internal else (20,20,22))[j]),le('qco',4 if internal else 8)])
                    case='gap three internal enumeration'
                else:
                    assert h<=3
                    # At h=3 each heavy costs exactly a-4. Two heavies
                    # require a>=6; three would violate the anchor cut.
                    n=0 if h<3 else 1 if a<6 else 2
                    text.append(le('(+ qci qco)',n*max(0,a-4)));case='low maximum'
                ans=solve(pref+'\n'.join(ss+text+['(check-sat)']))
                counts[case,ans]+=1
                if ans!='unsat':bad.append((a,h,T,internal,ans))
    print("finished T",T,"elapsed",round(monotonic()-start,1),flush=True)
print("exact joint all-interval tests, using separately certified projection bounds:",dict(counts))
print("non-UNSAT branches",bad)
```
