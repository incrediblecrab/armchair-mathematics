```python
from math import comb, prod
from functools import cache
from fractions import Fraction
from time import monotonic

@cache
def C(d):
    return comb(2*d,d)//(d+1)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def setup(kind):
    # Reserve one vertex per gap for old-chord palettes, two for bridge endpoints.
    r=1 if kind=="full-old" else 2
    v=[]; L=[]; R=[]
    n=0
    for i in range(8):
        v.append(n); n+=1
        if i in (0,4):
            (L if i==0 else R).extend(range(n,n+r))
            n+=r
    g,h=L[0],R[0]
    if kind=="full-old":
        D=[(a,b) for i,a in enumerate(v) for b in v[i+1:] if 1<b-a<n-1]
    else:
        marked=[v[i] for i in (0,1,4,5)]
        D=[(v[(i-1)%8],v[(i+1)%8]) for i in range(8)]
        D.extend((a,b) for i,a in enumerate(marked) for b in marked[i+1:])
        D.extend((a,b) for a in L for b in R)
        if kind=="bridges-and-marked-ears":
            D.extend(((a-1)%n,(a+1)%n) for a in marked)
    D=list(dict.fromkeys(tuple(sorted(e)) for e in D))
    assert all(1<b-a<n-1 for a,b in D)
    return r,n,D,g,h

def forms(n,D,g,h):
    E={}
    def rec(s,start,faces):
        fixed=1
        pair=[None,None]
        for f in faces:
            d=len(f)-2
            left=g in f and g+1 in f
            right=h in f and h+1 in f
            if left: pair[0]=f
            if right: pair[1]=f
            if not (left or right): fixed*=C(d)
        A,B=pair
        key=(0,len(A)-2,0) if A==B else (1,len(A)-2,len(B)-2)
        E[s]={key:fixed}
        for j in range(start,len(D)):
            a,b=D[j]
            for i,f in enumerate(faces):
                if a in f and b in f:
                    u,v=sorted((f.index(a),f.index(b)))
                    l,r=f[u:v+1],f[v:]+f[:u+1]
                    assert min(len(l),len(r))>=3
                    rec(s|1<<j,j+1,faces[:i]+faces[i+1:]+[l,r])
                    break
    rec(0,0,[tuple(range(n))])
    for j in range(len(D)):
        b=1<<j
        for s,w in E.items():
            if s&b:
                v=E[s^b]
                for k,x in w.items():
                    v[k]=v.get(k,0)-x
                    if v[k]==0: del v[k]
    def val(k):
        z,a,b=k
        return C(a)*C(b) if z else C(a)
    totals={s:sum(x*val(k) for k,x in v.items()) for s,v in E.items()}
    assert min(totals.values())>=0 and sum(totals.values())==C(n-2)
    return {s:v for s,v in E.items() if s.bit_count()>=2 and v}

S=1<<48

@cache
def at(K,key,p,q):
    # C_(p+q+a)/C_(p+q+K) or C_(p+a)C_(q+b)/C_(p+q+K).
    # Catalan consecutive ratios are increasing, so each decreases in p and q.
    z,a,b=key
    assert a<=K and b<=K
    if not z:
        v,w=(1,4**(K-a)) if p is None or q is None else (C(p+q+a),C(p+q+K))
    elif p is None and q is None:
        v,w=0,1
    elif p is None:
        v,w=C(q+b),4**(q+K-a)
    elif q is None:
        v,w=C(p+a),4**(p+K-b)
    else:
        v,w=C(p+a)*C(q+b),C(p+q+K)
    return v*S//w,(v*S+w-1)//w

def bounds(E,K,keys,box):
    a,b,c,d=box
    lim={k:(at(K,k,b,d)[0],at(K,k,a,c)[1]) for k in keys}
    return {s:sum(x*lim[k][x>0] for k,x in v.items()) for s,v in E.items()}

def solve(w,until):
    M=sorted((s for s,v in w.items() if v>0),key=lambda s:(-w[s],s))
    wt=[w[s] for s in M]
    d=max(map(int.bit_length,M),default=0)
    hits=[0]*d; stars=[0]*d; levels=[0]*(d+1)
    for i,s in enumerate(M):
        bit=1<<i
        levels[s.bit_count()]|=bit
        for k in bits(s):
            hits[k]|=bit; stars[k]+=wt[i]
    if max(stars,default=0)>S:
        return "split",0,None
    adj=[]
    for s in M:
        a=0
        for k in bits(s): a|=hits[k]
        adj.append(a)
    levels=[z for z in levels if z]
    nodes=0
    def go(U,room):
        nonlocal nodes
        nodes+=1
        if nodes%64==0 and monotonic()>until: raise TimeoutError
        if room<0: return []
        uncolored=U; left=room
        while uncolored:
            avail=uncolored
            left-=wt[(avail&-avail).bit_length()-1]
            if left<0: break
            while avail:
                bit=avail&-avail
                i=bit.bit_length()-1
                uncolored^=bit; avail&=~adj[i]
        else:
            return None
        for level in levels:
            for i in bits(U&level):
                U^=1<<i
                ans=go(U&adj[i],room-wt[i])
                if ans is not None: return [M[i]]+ans
        return None
    try: F=go((1<<len(M))-1,S)
    except TimeoutError: return "timeout",nodes,None
    if F is not None:
        assert sum(w[s] for s in F)>S and all(x&y for i,x in enumerate(F) for y in F[:i])
        return "split",nodes,F
    return "pass",nodes,None

def width(a,b):
    return Fraction(1,a+1)-(Fraction(1,b+1) if b is not None else 0)

def split(a,b):
    return 2*a+1 if b is None else min(b-1,(2*(a+1)*(b+1))//(a+b+2)-1)

def run(kind,start_total,budget):
    start=monotonic()
    r,n,D,g,h=setup(kind)
    E=forms(n,D,g,h); K=n-3
    keys=set().union(*(v.keys() for v in E.values()))
    k=start_total-r
    stack=[(k,None,k,None)]; solved=[]; unresolved=[]; calls=seen=0
    # Half-turn swaps the two gaps and preserves each of these palettes.
    def key(box):
        a,b,c,d=box
        if (a,float('inf') if b is None else b)>(c,float('inf') if d is None else d):
            return (c,d,a,b)
        return box
    covered=set()
    print(kind,"base",n,"chords",len(D),"nonsingleton polynomial masks",len(E),
          "both total gaps >=",start_total,flush=True)
    while stack and monotonic()<start+budget:
        box=stack.pop(); a,b,c,d=box
        if key(box) in covered: continue
        w=bounds(E,K,keys,box); seen+=1
        status,nodes,F=solve(w,min(start+budget,monotonic()+8))
        calls+=nodes
        if status=="pass":
            covered.add(key(box)); solved.append(box)
            continue
        if F:
            for p,q in {(a,c),(a,d),(b,c),(b,d)}:
                if p is None or q is None: continue
                def term(key):
                    z,i,j=key
                    return C(p+i)*C(q+j) if z else C(p+q+i)
                v=sum(x*term(t) for s in F for t,x in E[s].items())
                if v>C(p+q+K):
                    print("COUNTEREXAMPLE",kind,"base n,D,sides",n,D,(g,h),
                          "extra p,q",p,q,"complete gap sizes",r+p,r+q,
                          "masks,size,star",F,v,C(p+q+K),flush=True)
                    return True
        if (a==b and c==d) or max(a,c)>2048:
            unresolved.append(box)
            continue
        if width(a,b)>=width(c,d):
            t=split(a,b); assert a<=t and (b is None or t<b)
            stack.extend([(t+1,b,c,d),(a,t,c,d)])
        else:
            t=split(c,d); assert c<=t and (d is None or t<d)
            stack.extend([(a,b,t+1,d),(a,b,c,t)])
    print(kind,"complete",not stack and not unresolved,"rectangles certified / examined",
          len(solved),seen,"search nodes",calls,"seconds",round(monotonic()-start,2),
          "unresolved",len(unresolved)+len(stack),flush=True)
    print("sample certified closed rectangles in extra-gap coordinates",
          solved[:3],"; unbounded",[b for b in solved if b[1] is None or b[3] is None][:5],flush=True)

for args in [("full-old",7,95),("bridges",2,85),("bridges-and-marked-ears",4,90)]:
    if run(*args): break
```
