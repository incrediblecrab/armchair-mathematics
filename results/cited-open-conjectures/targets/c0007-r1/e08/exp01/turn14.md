```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Close the last 90-edge single-12-set branch before using the stronger
# pair bound. The central triangle of the sun is 013, not 012.
# With K4 and two disjoint triangles already excluded outside T, every
# outside red triangle contains at least two of 013: it must meet 013;
# if it meets only 0, it must also meet 135, hence contains 5, but 05
# would complete a red K4 on 0135. The other central vertices permute.
V=range(25)
E=list(combinations(V,2))
tri=lambda q:list(combinations(q,2))
class Form:
    def __init__(self):
        self.n=1; self.cs=[[1]]; self.cache={}
    def var(self):
        self.n+=1; return self.n
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return
        s.discard(-1); self.cs.append(sorted(s,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-v in a for v in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.cache:
            v=self.cache[key]=self.var()
            self.cs.append([-v,*key])
            self.cs.extend([v,-i] for i in key)
        return self.cache[key]
    def AND(self,*ls):return -self.OR(*(-v for v in ls))
    def cap(self,ls,k,g=1):
        ls=list(ls);k-=ls.count(1);a=[v for v in ls if abs(v)>1]
        if g==-1 or k>=len(a):return
        if k<0:self.add(-g);return
        if k==0:
            for v in a:self.add(-g,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.cs.extend(c if g==1 else [-g,*c] for c in f.clauses)
    def atleast(self,ls,k,g=1):
        ls=list(ls);self.cap([-v for v in ls],len(ls)-k,g)
    def lex(self,L,R):
        eq=1
        for a,b in zip(L,R):
            if a==b:continue
            self.add(-eq,-a,b)
            eq=self.AND(eq,-self.AND(a,-b),-self.AND(-a,b))
    def init_edges(self,fixed):
        self.X={p:fixed[p] if p in fixed else self.var() for p in E}
    def x(self,i,j):return self.X[min(i,j),max(i,j)]
    def degrees(self,e):
        D=2*e-175;self.flags=[]
        for i in V:
            row=[self.x(i,j) for j in V if i!=j]
            self.atleast(row,7)
            if all(abs(v)==1 for v in row):
                assert row.count(1)==7
                self.flags.append([]);continue
            self.cap(row,7+D)
            flags=[self.var() for _ in range(D)]
            self.flags.append(flags)
            for k,h in enumerate(flags,1):
                self.cap(row,6+k,-h);self.atleast(row,7+k,h)
                if k>1:self.add(-h,flags[k-2])
        flags=sum(self.flags,[])
        self.cap(flags,D);self.atleast(flags,D)
    def clique(self,k,col,vertices):
        def rec(q,can):
            if len(q)==k:
                self.add(*(col*self.X[p] for p in combinations(q,2)));return
            for t,a in enumerate(can):
                if len(q)+len(can)-t<k:break
                rec(q+(a,),[b for b in can[t+1:] if col*self.x(a,b)!=1])
        rec((),sorted(vertices))

def sun():
    T=range(12); O=range(12,25)
    groups=((0,1,2),(3,4,5),(6,7),(8,9),(10,11))
    colour=[i for i,G in enumerate(groups) for _ in G]
    fixed={(i,j):(-1 if (colour[i]-colour[j])%5 in (1,4) else 1)
           for i,j in combinations(T,2)}
    assert list(fixed.values()).count(1)==37
    SUN=[(12,13,14),(12,15,16),(13,15,17),(12,13,15)]
    for q in SUN:
        fixed.update(dict.fromkeys(tri(q),-1))
    C={12,13,15};P=set(O)-C
    for v,z in ((12,17),(13,16),(15,14)):fixed[v,z] = 1
    F=Form();F.init_edges(fixed);x=F.x
    F.degrees(90)
    for q in combinations(O,3):
        if len(C.intersection(q))<2:F.add(*(x(i,j) for i,j in tri(q)))
    for i in C:
        S=sorted(P|{i});L=[x(a,b) for a,b in tri(S)]
        F.atleast(L,29);F.cap(L,34)
        for a in S:F.atleast([x(a,b) for b in S if b!=a],5)
    L=[x(i,j) for i in T for j in O]
    F.cap(L,15);F.atleast(L,11)
    F.cap([x(i,j) for i,j in tri(O)],42)
    for j in O:F.cap([x(i,j) for i in T],5)
    for i,j in tri(T):
        if x(i,j)==-1:F.atleast([F.OR(x(i,k),x(j,k)) for k in O],2)
    for q in SUN:
        sees=[F.OR(*(x(i,j) for j in q)) for i in T]
        # The parts with a vertex invisible to q are independent in C5.
        whole=[F.AND(*(sees[i] for i in G)) for G in groups]
        for i in range(5):F.add(whole[i],whole[(i+1)%5])
        F.atleast(sees,7)
    for G in groups:
        for i,j in zip(G,G[1:]):F.lex([x(i,k) for k in O],[x(j,k) for k in O])
    for i in range(18,24):
        ks=[k for k in V if k not in (i,i+1)]
        F.lex([x(i,k) for k in ks],[x(i+1,k) for k in ks])
    F.clique(5,1,V);F.clique(6,-1,O)
    return F

def checked(cs,proof,deadline):
    with Solver(name='m22',bootstrap_with=cs) as v:
        k=0
        for line in list(proof or [])+['0']:
            if line.startswith('d'):continue
            if k%1024==0 and monotonic()>deadline:return None
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=v.propagate(assumptions=[-a for a in c])
            if ok:return None
            k+=1
            if not c:return k
            v.add_clause(c)
    return None

def lazy(F,B,maxpair):
    x=F.x;cuts=[]
    def add(ls):
        a=set(ls)-{-1};assert 1 not in a;cuts.append(list(a))
    for i,j in E:
        if B[i]>>j&1:continue
        S=[k for k in V if k not in (i,j) and not (B[i]|B[j])>>k&1]
        if len(S)>maxpair:
            add([x(i,j),*(x(v,k) for v in (i,j) for k in S[:maxpair+1])])
        for a in S:
            q=[k for k in S if k!=a and not B[a]>>k&1]
            if len(q)>5:add([x(i,j),x(i,a),x(j,a),
                             *(x(v,k) for v in (i,j,a) for k in q[:6])])
    def bk(q,can):
        if len(q)==6:
            add([-x(i,j) for i,j in tri(q)]);return
        while len(q)+can.bit_count()>=6:
            z=can&-can;can-=z;i=z.bit_length()-1
            bk(q+(i,),can&B[i])
    bk((),(1<<25)-1)
    return cuts

def verify_order(B,e,deadline):
    # The original descending-column mark/block recurrence, with vertices
    # placed from right to left. Future missing A,C slots are irrevocable.
    def go(t,rem,marked,blocked,suffix,loss):
        if monotonic()>deadline:raise TimeoutError
        if not rem:return suffix
        for v in V:
            bit=1<<v
            if not rem&bit:continue
            left=rem^bit;S=B[v]&left
            if S&blocked:continue
            # The order of the remaining rows is not fixed, so the minimum
            # of S and the first marked row are not yet known. Instead use
            # this search only on complete orders via the inward scan below.
        return None
    def inward(q,rem,r1,t3,r3,loss):
        if monotonic()>deadline:raise TimeoutError
        if not rem:return q
        for v in V:
            bit=1<<v
            if not rem&bit:continue
            s=B[v]&~rem
            t2=t4=c2=c4=False;u3=t3;a3=r3
            for j in reversed(q):
                z=1<<j
                if not s&z:continue
                if t4:break
                old=bool(r1&z);hi=bool(t3&z)
                c2|=old and not t2
                c4|=old and t2 and hi
                if old and t2 and not hi:a3|=z
                if t2:u3|=z
                t2|=old;t4|=hi
            else:
                L=loss+(len(q)>=2 and not c2)+(len(q)>=4 and not c4)
                if L<=90-e:
                    ans=inward(q+(v,),rem^bit,r1|s,u3,a3,L)
                    if ans is not None:return ans
        return None
    try:q=inward((),(1<<25)-1,0,0,0,0)
    except TimeoutError:return "order unknown"
    if q is None:return "no order"
    blue={(i,j) for i,j in E if B[q[i]]>>q[j]&1}
    r=sum(all(p not in blue for p in tri(z)) for z in combinations(V,5))
    a=sum(all(p in blue for p in ((i,f),(b,f),(b,h),(c,h),(c,j)))
          for i,b,c,j,h,f in combinations(V,6))
    assert (len(blue),r,a)==(e,0,0)
    print("verified red mask",hex(sum(1<<k for k,p in enumerate(E) if p not in blue)),
          "budget",e,"hits among 53130 five-sets and 177100 six-sets",r,a,flush=True)
    raise SystemExit

def solve(F,e,maxpair,deadline,proof_end):
    cuts=0
    while monotonic()<deadline:
        with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as s:
            ans=None
            while ans is None and monotonic()<deadline:
                s.conf_budget(1800);ans=s.solve_limited()
            if ans is None:return 'UNKNOWN',0,cuts
            if not ans:
                k=checked(F.cs,s.get_proof(),proof_end)
                return ('CHECKED' if k else 'unchecked'),k,cuts
            model=set(s.get_model())
            B=[sum(1<<j for j in V if j!=i and F.x(i,j) in model) for i in V]
            assert min(map(int.bit_count,B))==7 and sum(map(int.bit_count,B))==2*e
        new=lazy(F,B,maxpair)
        if not new:
            status=verify_order(B,e,min(deadline,monotonic()+1))
            if status!='no order':return status,0,cuts
            new=[[-v if v in model else v for v in F.X.values() if abs(v)>1]]
        F.cs.extend(new);cuts+=len(new)
    return 'UNKNOWN',0,cuts

start=monotonic();finish=start+271
F=sun()
ans,lines,cuts=solve(F,90,12,start+45,start+58)
print("90 delta=7 single T12 last sun branch:",ans,"RUP",lines,"cuts",cuts,flush=True)
sun_done=ans=='CHECKED'

ren=[[sum(1<<p[i] for i in range(4) if b>>i&1) for b in range(16)]
     for p in permutations(range(4))]
profiles=[]
pairs=tri(range(4))
for m in (5,6,7):
    for W in combinations_with_replacement([s for s in range(16) if s.bit_count()>=2],m):
        p=tuple(7-sum(s>>i&1 for s in W) for i in range(4))
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        if W==min(tuple(sorted(tr[b] for b in W)) for tr in ren):profiles.append((W,p))
assert len(profiles)==18
def anchor(W,p,e,maxpair):
    types=[0]*4+[1<<i for i in range(4) for _ in range(p[i])]+list(W)
    fixed={}
    for i,j in E:
        if i<4:fixed[i,j]=1 if types[j]>>i&1 else -1
        elif types[i]==types[j] and types[i].bit_count()==1:fixed[i,j]=1
    F=Form();F.init_edges(fixed);F.degrees(e);x=F.x
    for i,j in pairs:
        T=[k for k in V if k not in (i,j) and x(i,k)==x(j,k)==-1]
        t=len(T);assert 9<=t<=maxpair
        zs=[x(a,b) for a,b in tri(T)]
        F.atleast(zs,{9:16,10:20,11:29,12:37}[t]);F.cap(zs,4*t-10)
        for a in T:F.atleast([x(a,b) for b in T if b!=a],t-6)
        for a,b in tri(T):
            if x(a,b)!=1:
                F.cap([F.AND(-x(a,k),-x(b,k)) for k in T if k not in (a,b)],5,-x(a,b))
    for i,j in E:
        g=x(i,j)
        if g==1:continue
        common=[F.AND(x(i,k),x(j,k)) for k in V if k not in (i,j)]
        pen=[-h for h in F.flags[i]+F.flags[j]]
        F.cap(common+pen,maxpair-9+len(pen),-g)
    F.clique(5,1,V)
    for i in range(4,24):
        j=i+1
        if types[i]==types[j]:
            ks=[k for k in V if k not in (i,j)]
            F.lex([x(i,k) for k in ks],[x(j,k) for k in ks])
    return F

for e in (90,89,88):
    if e==88:
        print("88 delta=7 previously completely checked; delta=6 still open",flush=True)
        continue
    maxpair=11 if e==89 or sun_done else 12
    live=[];immediate=[]
    for ix,(W,p) in enumerate(profiles):
        sizes=[9+sum(s>>i&1 and s>>j&1 for s in W) for i,j in pairs]
        if max(sizes)>maxpair or any(sizes[z]==sizes[5-z]==12 for z in range(3)):
            immediate.append(ix)
        else:live.append(ix)
    print("budget",e,"max common red",maxpair,"arithmetic exclusions",immediate,flush=True)
    stop=(monotonic()+0.40*(finish-monotonic()) if e==90 else finish)
    checked_ids=[];open_ids=[]
    for t,ix in enumerate(live):
        if monotonic()>=stop:open_ids.append(ix);continue
        F=anchor(*profiles[ix],e,maxpair)
        deadline=monotonic()+max(0,stop-monotonic())/(len(live)-t)
        ans,k,c=solve(F,e,maxpair,deadline,stop)
        if ans=='CHECKED':checked_ids.append(ix)
        else:open_ids.append(ix)
        print(e,ix,ans,"RUP additions",k,"cuts",c,flush=True)
    print("budget",e,"delta=7 checked",checked_ids,"open",open_ids,flush=True)
```
