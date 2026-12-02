```python
from math import comb, prod
from functools import cache
from time import monotonic
from fractions import Fraction

@cache
def C(k):
    return comb(2*k,k)//(k+1)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def forms(m,D,g,h):
    # A descriptor (0,d,0) represents C_(p+q+d);
    # (1,a,b) represents C_(p+a)*C_(q+b).
    E={}
    def rec(s,start,faces):
        i=next(i for i,f in enumerate(faces) if g in f and (g+1)%m in f)
        j=next(j for j,f in enumerate(faces) if h in f and (h+1)%m in f)
        ds=[len(f)-2 for f in faces]
        key=(0,ds[i],0) if i==j else (1,ds[i],ds[j])
        E[s]={key:prod(x for k,d in enumerate(ds) if k not in (i,j) for x in [C(d)])}
        for k in range(start,len(D)):
            a,b=D[k]
            for z,f in enumerate(faces):
                if a in f and b in f:
                    u,v=sorted((f.index(a),f.index(b)))
                    l,r=f[u:v+1],f[v:]+f[:u+1]
                    if min(len(l),len(r))<3:
                        # Stretched original sides can themselves be in D.
                        assert {a,b} in ({g,(g+1)%m},{h,(h+1)%m})
                        # Splitting off a formal digon requires tracking the gap's side
                        # explicitly; the first two palettes never use this case.
                        raise ValueError("use a base with inserted vertices for old sides")
                    rec(s|1<<k,k+1,faces[:z]+faces[z+1:]+[l,r])
                    break
    rec(0,0,[tuple(range(m))])
    for j in range(len(D)):
        b=1<<j
        for s,w in E.items():
            if s&b:
                v=E[s^b]
                for k,x in w.items():
                    v[k]=v.get(k,0)-x
                    if not v[k]:
                        del v[k]
    return {s:w for s,w in E.items() if s.bit_count()>=2 and w}

S=1<<52
INF=None
@cache
def at(K,key,p,q):
    # Return floor and ceiling, scaled by S, of the containment term
    # divided by C_(p+q+K). Both coordinates are independently nonincreasing.
    typ,a,b=key
    if not typ:
        assert a<=K
        if p is None or q is None:
            v,w=1,4**(K-a)
        else:
            v,w=C(p+q+a),C(p+q+K)
    elif p is None and q is None:
        v,w=0,1
    elif p is None:
        v,w=C(q+b),4**(q+K-a)
    elif q is None:
        v,w=C(p+a),4**(p+K-b)
    else:
        assert a<=K and b<=K
        v,w=C(p+a)*C(q+b),C(p+q+K)
    v*=S
    return v//w,(v+w-1)//w

def bounds(E,K,keys,box):
    a,b,c,d=box
    lim={k:(at(K,k,b,d)[0],at(K,k,a,c)[1]) for k in keys}
    return {s:sum(x*lim[k][x>0] for k,x in v.items()) for s,v in E.items()}

def certify(w,until):
    M=sorted((s for s,v in w.items() if v>0),key=lambda s:(-w[s],s))
    wt=[w[s] for s in M]
    d=max(map(int.bit_length,M),default=0)
    hits=[0]*d
    levels=[0]*(d+1)
    for i,s in enumerate(M):
        bit=1<<i
        levels[s.bit_count()]|=bit
        for k in bits(s):
            hits[k]|=bit
    adj=[]
    for s in M:
        a=0
        for k in bits(s):
            a|=hits[k]
        adj.append(a)
    levels=[v for v in levels if v]
    calls=0
    def go(U,room):
        nonlocal calls
        calls+=1
        if calls%128==0 and monotonic()>until:
            raise TimeoutError
        if room<0:
            return []
        uncolored=U
        left=room
        while uncolored:
            avail=uncolored
            left-=wt[(avail&-avail).bit_length()-1]
            if left<0:
                break
            while avail:
                bit=avail&-avail
                i=bit.bit_length()-1
                uncolored^=bit
                avail&=~adj[i]
        else:
            return None
        for level in levels:
            for i in bits(U&level):
                U^=1<<i
                ans=go(U&adj[i],room-wt[i])
                if ans is not None:
                    return [M[i]]+ans
        return None
    F=go((1<<len(M))-1,S)
    if F is not None:
        assert sum(w[s] for s in F)>S and all(x&y for i,x in enumerate(F) for y in F[:i])
    return F,calls

def width(a,b):
    return Fraction(1,a+1)-(Fraction(1,b+1) if b is not None else 0)

def split(a,b):
    return 2*a+1 if b is None else min(b-1,(2*(a+1)*(b+1))//(a+b+2)-1)

def run(m,extra,g,h,k,budget):
    D=[tuple(sorted(((i-1)%m,(i+1)%m))) for i in range(m)]+extra
    E=forms(m,D,g,h)
    keys=set().union(*(v.keys() for v in E.values()))
    K=m-3
    # Integer parameters with min(p,q)<k were covered by the one-gap
    # certificates, using reflection/half-turn to interchange the two gaps.
    stack=[(k,INF,k,INF)]
    solved=[]
    calls=0
    start=monotonic()
    seen=0
    while stack and monotonic()-start<budget and seen<12000:
        box=stack.pop()
        a,b,c,d=box
        if a>1536 or c>1536:
            stack.append(box)
            break
        w=bounds(E,K,keys,box)
        seen+=1
        try:
            F,nodes=certify(w,start+budget)
        except TimeoutError:
            stack.append(box)
            break
        calls+=nodes
        if F is None:
            solved.append(box)
            continue
        # A box upper bound is not a certificate of a hit: test actual counts.
        for p,q in {(a,c),(a,d),(b,c),(b,d)}:
            if p is None or q is None:
                continue
            def term(key):
                z,x,y=key
                return C(p+q+x) if not z else C(p+x)*C(q+y)
            v=sum(x*term(key) for s in F for key,x in E[s].items())
            if v>C(p+q+K):
                print("COUNTEREXAMPLE",m,D,g,h,p,q,F,v,C(p+q+K),flush=True)
                return True
        if a==b and c==d:
            print("rounding prevented certification at",m,box,flush=True)
            stack.append(box)
            break
        if width(a,b)>=width(c,d):
            t=split(a,b)
            assert a<=t and (b is None or t<b)
            stack.extend([(t+1,b,c,d),(a,t,c,d)])
        else:
            t=split(c,d)
            assert c<=t and (d is None or t<d)
            stack.extend([(a,b,t+1,d),(a,b,c,t)])
    print("base",m,"both gap lengths >=",k,"complete",not stack,
          "rectangles certified / examined",len(solved),seen,"search nodes",calls,
          "seconds",round(monotonic()-start,2),flush=True)
    print("certified unbounded rectangles",
          [box for box in solved if box[1] is None or box[3] is None][:30],
          "remaining stack",stack[:12],flush=True)

for args in [(9,[(0,4),(0,5),(1,4),(1,5)],0,4,7,125),
             (10,[(0,5),(2,7)],2,7,5,125)]:
    if run(*args):
        break
```
