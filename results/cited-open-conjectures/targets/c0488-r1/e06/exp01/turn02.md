```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter

def pack(h): return int.from_bytes(bytes(h), "little")
def hv(a): return tuple(a.to_bytes(9, "little"))
guard = pack([128]*9)
def le(a,b): return ((guard+b-a)&guard)==guard
def coeff(a,i): return (a>>(8*i))&255
def top(a): return (a.bit_length()-1)//8
def n(a): return sum(hv(a))
def t(a): return sum(hv(a)[5:])

@cache
def mg(x,i):
    y=0
    for j in range(i,0,-1):
        if not x: break
        k=j
        while comb(k+1,j)<=x: k+=1
        x-=comb(k,j)
        y+=comb(k+1,j+1)
    return y

types=[(v,q) for v in range(5) for q in range(v+1)]
U={}; S={}
for T in types:
    v,q=T
    u=[1]
    for d in [2]*q+[3]*(v-q):
        w=[0]*(len(u)+d-1)
        for i,x in enumerate(u):
            for j in range(d): w[i+j]+=x
        u=w
    U[T]=pack(u)
    V={0}
    def gen(i,p,a):
        if i==len(u):
            V.add(a)
            return
        k=u[i]
        if i>=2:
            k=min(k,mg(p,i-1)-int(p>0 and i>= (2 if q==v else 3)))
        for x in range(k+1): gen(i+1,x,a+(x<<(8*i)))
    gen(1,1,1)
    S[T]=V

def link(a,T):
    return U[T]-int.from_bytes(a.to_bytes(top(U[T])+1,"little"),"big")

main=(4,0)
def refine(S):
    D={}
    for T,V in S.items():
        v,q=T
        gs=[[] for _ in range(9)]
        for a in V:
            if not a: continue
            j=top(a)
            if a==int.from_bytes(a.to_bytes(j+1,"little"),"big"):
                gs[j].append(a)
        for j,G in enumerate(gs):
            M=[]
            for g in sorted(G,key=n):
                if not any(le(b,g) for b in M): M.append(g)
            gs[j]=M
        out=set()
        for a in V:
            if link(a,T) not in V: continue
            if not a:
                out.add(a); continue
            w=coeff(a,1); qmin=max(0,q+w-v)
            if a not in S[w,qmin]: continue
            if coeff(a,2)<comb(w+1,2) and a not in S[w,max(1,qmin)]: continue
            j=top(a)
            if a-(1<<(8*j)) not in V: continue
            if any(not any(le(g,a) for g in gs[i]) for i in range(2,j+1)): continue
            out.add(a)
        D[T]=out
    return D

def stabilize(S):
    while True:
        D=refine(S)
        if all(len(D[T])==len(S[T]) for T in types): return D
        S=D

S=stabilize(S)
print("after link/essential variables/top deletion/Gorenstein quotient closure:",
      [(T,len(S[T])) for T in types],flush=True)

def predicates(S):
    @cache
    def double(a,v,q):
        # A quadric that factors as L*M and starts a type-(v,q) CI.
        V=S[v-1,q-1]
        pairs=[]
        for b in V:
            x=a-b
            if x<0 or x%256: continue
            c=x>>8
            if c in V and le(c,a):
                if le(c,b): return True
                pairs.append((b,c))
        return any(le(c,e) and le(g,b)
                   for i,(b,c) in enumerate(pairs) for e,g in pairs[i+1:])

    @cache
    def cubic(a,v,k,three):
        # k=0: start the CI with L*Q'. k=1: start with P,L*Q',
        # where P is an irreducible quadric and P does not divide L*Q'.
        B=S[v-1,k]; E=S[v,k+1]
        left=[]; right=[]
        for b in B:
            x=a-b
            if x>=0 and not x%256:
                c=x>>8
                if c in E and le(c,a) and (not three or double(c,v,1)):
                    left.append((b,c))
            e=a-(b<<16)
            if e in E and le(b,a) and (not three or double(e,v,1)):
                right.append((e,b))
        return any(le(c,e) and le(g,b) for b,c in left for e,g in right)

    @cache
    def generic_linear(a,v,q):
        # b=h(A/L), c_i=rank(L:A_i -> A_{i+1}). Generic L has
        # rank >= ceil(h_{i+1}/v) simultaneously, since v images span.
        if not v: return True
        h=hv(a)
        lower=pack([(x+v-1)//v for x in h[1:]])
        generic=False
        bounds=[]
        for i in range(1,top(a)):
            k=min(h[i],h[i+1])-1
            while k>=0 and (h[i]-k)*(h[i+1]-k)<=v-1:
                k-=1
            if k+1<min(h[i],h[i+1]): bounds.append((i,k+1))
        C=S[v,q]
        B=S[v-1,max(q-1,0)]
        Bgen=S[v-1,min(q,v-1)]
        for b in B:
            if coeff(b,1)!=v-1 or coeff(b,0)!=1: continue
            x=a-b
            if x<0: continue
            c=x>>8
            if c not in C or not le(c,a): continue
            if b in Bgen and le(lower,c): generic=True
            if bounds: bounds=[(i,k) for i,k in bounds if coeff(c,i)>k]
            if generic and not bounds: return True
        return False

    @cache
    def geom(a,T):
        v,q=T
        if not a or v<2 or coeff(a,1)<v: return True
        if not generic_linear(a,v,q): return False
        h2=coeff(a,2); h3=coeff(a,3)
        nq=comb(v+1,2)-h2
        if nq>=2 and a not in S[v,2]:
            # Every pair shares a factor, hence the whole space has
            # one common L, with nq independent linear cofactors.
            if nq>v or not any(a-(c<<8) in S[v-1,0] and le(c,a)
                                for c in S[v-nq,0]): return False
        if q:
            if double(a,v,q): return True
            if h2<=2*(v-1) or v==2: return False
            # In R/(P), P irreducible, multiplication P(R_1) x
            # P((R/P)_2) -> P((R/P)_3) is finite onto its image:
            # the pullback of O(1) is ample. Intersect with I_3/(P)_3.
            return h3>(v-1)+comb(v+1,2)-2 or cubic(a,v,1,False)
        if h3<=3*(v-1): return cubic(a,v,0,True)
        if h3<=(v-1)+comb(v+1,2)-1 or nq: return cubic(a,v,0,False)
        return True
    return geom

# Strengthen the small and mixed types first, including their links.
for it in range(8):
    geom=predicates(S)
    D={T:({a for a in V if geom(a,T)} if T!=main else V)
       for T,V in S.items()}
    D=stabilize(D)
    losses=sum(len(S[T])-len(D[T]) for T in types)
    print("mixed-type round",it+1,"removed",losses,flush=True)
    S=D
    if not losses: break

omega=sorted((p for p in product(range(4),repeat=5)
              if sum(p)==3 and 3 not in p[1:4]),reverse=True)
threshold=[81-sum(x*3**(3-i) for i,x in enumerate(p[:4])) for p in omega]
geom=predicates(S)
def passes(a):
    return geom(a,main) and geom(link(a,main),main)

focus=sorted((a for a in S[main] if n(a)==41 and t(a)>=6 and passes(a)),key=hv)
print("focus length 41:",len(focus),[hv(a) for a in focus],flush=True)
W=sorted((a for a in S[main] if n(a)<=threshold[t(a)] and passes(a)),key=hv)
mins=[min((n(a) for a in W if t(a)==i),default=None) for i in range(32)]
print("minima:",mins)
bad=[a for a in W if n(a)<threshold[t(a)]]
print("violations by t:",sorted(Counter(map(t,bad)).items()))
print("all violating numerical vectors:",[(t(a),n(a),hv(a)) for a in bad])
```
