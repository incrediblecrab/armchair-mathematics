```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from collections import defaultdict, Counter
import subprocess
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In the degree-25 branch use the actual peeling slots, not longest-path
# proxies. If d_i=25-deg_blue(i), then e_red=280+sum(d_i)/2. Each
# of the two alternating shortest-edge peelings uses exactly e_red slots:
# the graph is empty after round 8, since a surviving edge extends inward
# through the preceding eight rounds to a forbidden path. Consequently
# missing_left + missing_right + sum(d_i) = 8, not merely <=16.
start=monotonic()
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
using namespace std;
using U=unsigned;
using G=array<U,18>;
U bit(int i){return 1u<<i;}
U low(int i){return bit(i)-1;}
int pc(U t){return __builtin_popcount(t);}
int lb(U t){return __builtin_ctz(t);}
void edge(G &g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
bool units(const G&r,G&b){
    int L[18][18],R[18][18],A[18][18],B[18][18];
    for(int i=17;i>=0;--i){
        L[i][i]=R[i][i]=1;
        for(int j=i+1;j<18;++j){
            bool e=r[i]&bit(j);
            L[i][j]=max(L[i][j-1],1+e*R[i+1][j]);
            R[i][j]=max(R[i+1][j],1+e*L[i][j-1]);
            if(max(L[i][j],R[i][j])>=10)return false;
        }
    }
    for(int i=0;i<18;++i)for(int j=17;j>i;--j){
        int a=0,c=0;
        if(j<17){a=A[i][j+1];if(r[i]&bit(j+1))a=max(a,B[i][j+1]+1);}
        if(i){c=B[i-1][j];if(r[j]&bit(i-1))c=max(c,A[i-1][j]+1);}
        A[i][j]=a;B[i][j]=c;
        if(max(a+1+R[i+1][j],c+1+L[i][j-1])>=10)edge(b,i,j);
    }
    return true;
}
bool ok(U q,int a,G&r,G&b){
    U s=low(18)^q;
    for(;;){
        G rr=r,bb=b;
        if(!units(r,b))return false;
        int L[18],R[18];
        for(int j=0;j<18;++j){
            L[j]=1;
            for(int i=0;i<j;++i)if(b[j]&bit(i))L[j]=max(L[j],1+L[i]);
            if(L[j]>=4)return false;
        }
        for(int i=17;i>=0;--i){
            R[i]=1;
            for(int j=i+1;j<18;++j)if(b[i]&bit(j))R[i]=max(R[i],1+R[j]);
        }
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)
            if(L[i]+R[j]>=4)edge(r,i,j);
        int d[18],rc[18],spent=0;
        for(int i=0;i<18;++i){
            if(r[i]&b[i])return false;
            rc[i]=pc(r[i]&((q&bit(i))?s:q));
            int ex=(q&bit(i)) && i>a && (b[i]&s&low(i)&~low(a+1))?7:0;
            d[i]=max(0,rc[i]+ex-6);spent+=d[i];
        }
        if(spent>8||d[a])return false;
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j){
            if(bool(bit(i)&q)!=bool(bit(j)&q))continue;
            U opp=(q&bit(i))?s:q, mid=low(j)&~low(i+1);
            int k=max({1+pc(r[i]&r[j]&opp),1+rc[i]+rc[j],
                       10+pc(r[i]&r[j]&opp)-pc(mid&opp&~(r[i]|r[j]))});
            int av=8-spent+d[i]+d[j];
            if(k>av){
                for(U z=b[i]&mid;z;z&=z-1)edge(r,j,lb(z));
                for(U z=b[j]&mid;z;z&=z-1)edge(r,i,lb(z));
            }else if(b[i]&b[j]&mid){
                for(U z=b[i]&b[j]&opp&~mid;z;z&=z-1){
                    int v=lb(z);
                    if(4+rc[i]+rc[j]+rc[v]>av+d[v])return false;
                }
            }
        }
        if(rr==r && bb==b)return true;
    }
}
int main(){
    for(U q=1;q<bit(18);q+=2)if(pc(q)==9){
        U s=low(18)^q;G r{},b{};
        for(int i=0;i<18;++i)r[i]=((q&bit(i))?q:s)^bit(i);
        units(r,b);
        for(int a=0;a<lb(s);++a){
            G x=r,y=b;for(U z=s;z;z&=z-1)edge(y,a,lb(z));
            if(ok(q,a,x,y)){
                printf("%u %d",q,a);
                for(auto row:x)printf(" %u",row);
                for(auto row:y)printf(" %u",row);
                puts("");
            }
        }
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"filter.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"filter.cpp"),"-o",str(p/"filter")],check=True)
    records=[list(map(int,s.split())) for s in subprocess.check_output([str(p/"filter")],text=True).splitlines()]
assert len(records)==1870

class F:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def cap(self,l,k):
        c=CardEnc.atmost(l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=c.nv; self.cl.extend(c.clauses)
    def either(self,a,b):
        z=self.var(); self.cl.extend(([-a,z],[-b,z],[a,b,-z])); return z
    def both(self,a,b):
        return -self.either(-a,-b)
    def thresholds(self,l,cap):
        yes=self.var(); self.add(yes)
        row=[yes]+[-yes]*cap
        for i,x in enumerate(l):
            new=[yes]
            for t in range(1,cap+1):
                if t>i+1: new.append(-yes); continue
                z=self.var(); a,b=row[t],row[t-1]
                self.cl.extend(([-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]))
                new.append(z)
            row=new
        return row

N=40
V=range(N); K=range(18); X=range(18,40)
f=F()
E=[[0]*N for _ in V]
for i,j in combinations(V,2): E[i][j]=E[j][i]=f.var()
two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
exc=[]; D=[]
for i in V:
    t=f.thresholds([-E[i][j] for j in V if i!=j],23)
    f.add(t[14]); f.add(-t[23]); D.append(t)
    exc+=t[15:23]
f.cap(exc,8)

# For a forward blue path with both endpoints in one interval, count
# their neighbors in the complementary interval. A three-vertex path's
# common neighbors there form a red clique. A four-vertex path has no
# common neighbor there at all. These tests are valid across the linear cut.
for U,W in ((K,X),(X,K)):
    n=len(W)
    H={i:f.thresholds([E[i][x] for x in W],n) for i in U}
    for i,j in combinations(U,2):
        if j<i+2: continue
        p3=two[i,j]
        for t in range(1,n+1):
            t2=n+10-t
            if 1<=t2<=n: f.add(-p3,-H[i][t],-H[j][t2])
        if j<i+3: continue
        p4=f.var()
        for h in range(i+2,j): f.add(-two[i,h],-E[h][j],p4)
        if U is K: f.add(-p4)
        else:
            for t in range(1,n+1): f.add(-p4,-H[i][t],-H[j][n+1-t])
    for y in W:
        left={}; right={}
        for i in U:
            a=left[i]=f.var(); b=right[i]=f.var()
            for x in W:
                if x<y: f.add(-E[i][x],-E[x][y],a)
                if x>y: f.add(-E[i][x],-E[x][y],b)
        for i,j in combinations(U,2): f.add(-E[i][j],-left[j],-right[i])

paths=((0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4))
marks_by_u={5:set(range(1,6)),17:set(range(7)),6:set(range(6)),16:set(range(8)),
            7:set(range(7)),15:set(range(8)),8:set(range(7)),14:set(range(8)),
            9:set(range(8)),13:set(range(8)),10:set(range(8)),12:set(range(8)),11:set(range(8))}

def build(u):
    g=F(f.n)
    o=list(range(N-u,N))+list(range(N-u))
    L,R={},{}
    for t in range(2,11):
        for d in range(t-1,N):
            for i in range(N-d):
                j=i+d
                for H,J,sm,inn in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                    z=[] if t==10 else [g.var()]
                    g.add(E[o[i]][o[j]],*([-J[t-1,*inn]] if t>2 else []),*z)
                    if z:
                        H[t,i,j]=z[0]
                        if (t,*sm) in H: g.add(-H[t,*sm],*z)
    miss=[]
    for flip in range(2):
        live={(i,j):-E[o[i]][o[j]] for i,j in combinations(V,2)}
        slots=[]
        for t in range(1,9):
            cont={}
            for b in range(N-t):
                pairs=([(b,j) for j in range(b+t,N)] if (t+flip)%2 else
                       [(i,N-1-b) for i in range(N-1-b-t,-1,-1)])
                prev=None
                for key in pairs:
                    x=live[key]
                    if prev is None: prev=x; continue
                    if t<8: cont[key]=g.both(prev,x)
                    else: g.add(-prev,-x)
                    prev=g.either(prev,x)
                slots.append(-prev)
            live=cont
        assert len(slots)==284
        g.cap(slots,4)
        miss+=slots
    g.cap(exc+miss,8)
    def full(q,z):
        for i,j in combinations(q,2): g.add(-z,-E[i][j])
        for x in V:
            if x in q: continue
            ss=sorted((*q,x),key=o.index); rank=ss.index(x)
            cc=set()
            for p in paths:
                h=p.index(rank)
                cc.add(tuple(sorted(E[x][ss[p[j]]] for j in (h-1,h+1) if 0<=j<10)))
            for c in cc:
                if not any(set(b)<set(c) for b in cc): g.add(-z,*c)
    words=defaultdict(list)
    for mask,a,*rows in records:
        if a in marks_by_u[u]: words[mask].append((a,rows))
    cases=[]
    for mask,opts in words.items():
        w=g.var()
        full([i for i in K if mask>>i&1],w)
        full([i for i in K if not(mask>>i&1)],w)
        selectors=[]
        # Preserve colors common to all surviving marks before choosing a mark.
        for i,j in combinations(K,2):
            for col in (0,1):
                if all(rows[18*col+i]>>j&1 for _,rows in opts):
                    g.add(-w,E[i][j] if col else -E[i][j])
        for a,rows in opts:
            z=g.var(); selectors.append(z); g.add(-z,w); g.add(-z,-D[a][15])
            for i,j in combinations(K,2):
                if rows[i]>>j&1: g.add(-z,-E[i][j])
                elif rows[18+i]>>j&1: g.add(-z,E[i][j])
        g.add(-w,*selectors)
        cases.append((mask,w))
    return g,o,cases

def verify(m,o):
    pos={v for v in m if v>0}
    b=[[i!=j and E[o[i]][o[j]] in pos for j in V] for i in V]
    t=[[int(i!=j and not b[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j))) if i!=j and not b[i][j]
            else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    R=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(b[a][v] and b[v][c] and b[c][d] and b[d][e] and b[e][a] for a,v,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper triangle row masks, absolute linear indices",
          [sum(1<<j for j in range(i+1,N) if b[i][j]) for i in V],"I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

for u in (17,5,16,6,15,7,14,8,13,9,12,10,11):
    if monotonic()-start>252: break
    g,o,cases=build(u)
    initial=len(cases)
    deadline=min(start+272,monotonic()+34)
    with Solver(name='m22',bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        for budget in (40,180,750,3000):
            left=[]
            for idx,(mask,w) in enumerate(cases):
                if monotonic()>deadline: left+=cases[idx:]; break
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=[w])
                if ans: verify(s.get_model(),o)
                if ans is None: left.append((mask,w))
                else: s.add_clause([-w])
            cases=left
            if not cases or monotonic()>deadline: break
    print("start",u,"normalized words",initial,"UNSAT",initial-len(cases),
          "remaining",len(cases),"Q masks" if len(cases)<=60 else "first/last 5 masks",
          [m for m,w in (cases if len(cases)<=60 else cases[:5]+cases[-5:])],
          "elapsed",round(monotonic()-start,1),flush=True)
```
