```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache

# b=11, simultaneous seven-point red+h line and seven-point blue line.
# Red+h line at infinity. The seven blue anchors have coordinates
# (s_i,0), s_0<...<s_6. A,B denote the two exceptional red points.
# Each A,B already joins six blues in the six red directions, leaving
# at most five blues on exceptional blue secants through each.
# No blue lies on two exceptional secants: it must witness a red pair,
# and such a pair must involve A or B. Thus the anchor line cannot be
# exceptional. Of the seven marked directions, six are nonhorizontal.
# Every one of the four exterior blues has six regular anchor rays and
# one exceptional anchor ray. In slope order (use cotangent) the six
# regular intercepts are strictly increasing or strictly decreasing.

maps=[]
for miss in range(7):
    ix=tuple(s for s in range(7) if s!=miss)
    maps.extend([(miss,ix),(miss,ix[::-1])])

def possible_cross(a,b):
    # Intercepts f(t)-g(t) form a nonconstant affine function, or a
    # nonzero constant. The sign pattern must be consistent with that.
    sig=[(x>y)-(x<y) for x,y in zip(a,b)]
    return sig.count(0)<=1 and (sig==sorted(sig) or sig==sorted(sig,reverse=True))

def pack(weights,cap):
    if not weights: return True
    w,*rest=weights
    return any(x>=w and pack(rest,cap[:i]+(x-w,)+cap[i+1:]) for i,x in enumerate(cap))

def diagram(J):
    m0=[maps[j][0] for j in J]
    f=[maps[j][1] for j in J]
    if not all(possible_cross(f[a],f[b]) for a,b in combinations(range(4),2)): return
    F=[127]
    for s in range(7):
        groups=defaultdict(list)
        for i in range(4):
            q=-1 if s==m0[i] else f[i].index(s)
            groups[q].append(i)
        for g in groups.values():
            if len(g)>=2:
                F.append((1<<s)+sum(1<<(7+i) for i in g))
    extras=[]
    for a,b in combinations(range(4),2):
        mask=(1<<(7+a))|(1<<(7+b))
        n=sum((t&mask)==mask for t in F)
        if n>1: return
        if n==0: extras.append((a,b))
    # W_B >=34 and <=35: at most one exterior-exterior secant not
    # meeting an anchor, and such a secant can contain only two blues.
    if len(extras)>1: return
    if extras:
        a,b=extras[0]
        # Both endpoints already use their sole exceptional secant,
        # so the additional secant must be horizontal or in one of
        # the six other marked directions. At a nonhorizontal marked
        # direction their intercepts would be equal. Thus horizontal.
        # Equal ordinate requires intercept functions with equal slope,
        # hence same orientation and the same span of anchor values.
        if (f[a][0]<f[a][-1])!=(f[b][0]<f[b][-1]): return
        al,ar=sorted((f[a][0],f[a][-1])); bl,br=sorted((f[b][0],f[b][-1]))
        if (al<=bl and br<=ar or bl<=al and ar<=br) and (al,ar)!=(bl,br): return
    return tuple(sorted(F)),tuple(extras),tuple(sorted((v+1 for v in Counter(m0).values()),reverse=True))

def key(J):
    # Simultaneously reverse slope order and/or anchor order.
    return min(tuple(sorted(2*((6-maps[j][0]) if u else maps[j][0])
                               +((j%2)^u^v) for j in J)) for u in (0,1) for v in (0,1))

hist=Counter()
reps=[]
for J in combinations(range(14),4):
    result=diagram(J)
    if result is None: continue
    F,extra,w=result
    if not pack(w,(5,5)): continue
    hist[34+len(extra),w]+=1
    if key(J)==J: reps.append((J,extra,w))

print("unlabelled exterior blues, oriented anchor/slope orders:",
      sorted(hist.items()),flush=True)
print("representatives modulo the two reversals",len(reps),reps,flush=True)

# Exact algebraic screen. d_0=0,d_5=1 and s_0=0,s_6=1 by affine
# rescaling. The nonconstant multiplier is literally the difference
# between the two endpoint intercepts, so no reciprocal is needed.
import sympy as sp
s=(sp.Integer(0),)+sp.symbols('s1:6')+(sp.Integer(1),)
d=(sp.Integer(0),)+sp.symbols('d1:5')+(sp.Integer(1),)
v=s[1:6]+d[1:5]
status=Counter()
for J,extra,w in reps:
    f=[maps[j][1] for j in J]
    eq=[s[p[i]]-s[p[0]]-(s[p[5]]-s[p[0]])*d[i] for p in f for i in range(1,5)]
    if extra:
        a,b=extra[0]
        eq.append((s[f[a][5]]-s[f[a][0]])-(s[f[b][5]]-s[f[b][0]]))
    # Saturate by all adjacent gaps to remove collapsed point artifacts.
    # First do cheap linear elimination before a Groebner basis.
    sub={}
    eq=[sp.expand(e) for e in eq]
    while True:
        found=next(((e,x) for e in eq if e!=0 for x in v
                    if x in e.free_symbols and sp.diff(e,x).is_Rational and sp.diff(e,x)!=0),None)
        if not found: break
        e,x=found
        val=sp.expand(x-e/sp.diff(e,x))
        sub={z:sp.expand(t.subs(x,val)) for z,t in sub.items()}
        sub[x]=val
        eq=[sp.expand(t.subs(x,val)) for t in eq if t!=e]
    gaps=[sp.expand((b-a).subs(sub,simultaneous=True)) for seq in (s,d) for a,b in zip(seq,seq[1:])]
    if any(t.is_nonpositive for t in gaps) or any(t.is_Rational and t!=0 for t in eq):
        status['linear rejection']+=1
        continue
    rem=tuple(x for x in v if x not in sub)
    if not rem:
        status['strict rational solution']+=1
        print("rational intercept solution",J,tuple(t.subs(sub,simultaneous=True) for t in s),
              tuple(t.subs(sub,simultaneous=True) for t in d),flush=True)
        continue
    eq=[t for t in eq if t!=0]
    gb=sp.groebner(eq,*rem,order='grevlex',domain=sp.QQ)
    if gb.contains(sp.Integer(1)) or any(gb.reduce(t)[1]==0 for t in gaps):
        status['ideal rejection']+=1
        continue
    if len(rem)==1:
        x=rem[0]
        test=sp.reduce_inequalities([sp.Eq(p.as_expr(),0) for p in gb.polys]+[g>0 for g in gaps],x)
        if test==False:
            status['univariate real rejection']+=1
            continue
        status['strict real intercept solution']+=1
        print("real intercept solution",J,x,test,sub,flush=True)
    else:
        status['unresolved']+=1
        print("residual",J,rem,[p.as_expr() for p in gb.polys],gaps,flush=True)
print("exact affine-intercept screen",dict(status))
```
