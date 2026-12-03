```python
from itertools import combinations
from pathlib import Path
from time import monotonic
from math import comb
import shutil, subprocess, tempfile
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()

def rup(C, proof):
    with Solver(name='m22', bootstrap_with=C) as v:
        n = 0
        for line in proof:
            w = line.split()
            if not w or w[0] == 'd':
                continue
            c = list(map(int, w))
            assert c.pop() == 0
            assert not v.propagate(assumptions=[-a for a in c])[0], n
            v.add_clause(c)
            n += 1
            if not c:
                return n
        assert not v.propagate()[0]
        return n

# Finish the interrupted exact enumeration. Only the 37-blue-edge words
# are needed, by the checked local lemma in turn 17.
E12 = tuple(combinations(range(12), 2))
idx = {e:i+1 for i,e in enumerate(E12)}
C = [[idx[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
for a,b,c,d,e,f in combinations(range(12),6):
    C.append([-idx[a,f],-idx[b,f],-idx[b,e],-idx[c,e],-idx[c,d]])
pool = IDPool(start_from=67)
for ls,k in ((list(idx.values()),37), ([-v for v in idx.values()],29)):
    C.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
words, blocks = [], []
with Solver(name='g4', bootstrap_with=C) as s:
    while s.solve():
        pos=set(s.get_model())
        words.append([sum(1<<j for j in range(12)
                          if j!=i and idx[min(i,j),max(i,j)] in pos) for i in range(12)])
        block=[-v if v in pos else v for v in idx.values()]
        blocks.append(block)
        s.add_clause(block)
assert len(words)==30
with Solver(name='g4',bootstrap_with=C+blocks,with_proof=True) as s:
    assert not s.solve()
    print("37-edge T catalogue:",len(words),"closing RUP",rup(C+blocks,s.get_proof() or []),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <iostream>
using namespace std;
int B[18],ordr[18],first_order[18],first_adj[18],Tadj[12];
long long stages[5]={},candidates=0,byfirst[20]={},byp[20]={};
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
bool safe(int n){
    int seen=0,late=0,starts=0,pre[18]={};
    for(int h=0;h<n;h++){
        int v=ordr[h],z=B[v]&seen;
        for(int s=z&starts;s;s&=s-1)if(z&pre[ix(s)])return false;
        int add=0;
        for(int s=z&late;s;s&=s-1)add|=pre[ix(s)];
        starts|=z&add;late|=z;pre[v]=seen;seen|=1<<v;
    }
    return true;
}
void insertD(int n,int first){
    if(n==18){
        int ft=19,p=0;
        for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)
            if(!(B[ordr[a]]>>ordr[b]&1))for(int c=b+1;c<18;c++)
                if(!(B[ordr[a]]>>ordr[c]&1)&&!(B[ordr[b]]>>ordr[c]&1)){
                    ft=min(ft,c+1);p=max(p,a+1);
                }
        byfirst[ft]++;byp[p]++;
        if(stages[4]==1){copy(ordr,ordr+18,first_order);copy(B,B+18,first_adj);}
        return;
    }
    for(int at=first;at<=n;at++){
        for(int j=n;j>at;j--)ordr[j]=ordr[j-1];
        ordr[at]=n;
        if(safe(n+1)){stages[n-13]++;insertD(n+1,at+1);}
        for(int j=at;j<n;j++)ordr[j]=ordr[j+1];
    }
}
int main(){
    // Check scan against the literal path definition on all 6-vertex masks.
    for(int m=0;m<32768;m++){
        fill(B,B+18,0);for(int i=0;i<6;i++)ordr[i]=i;
        for(int i=0,k=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(m>>k&1){
            B[i]|=1<<j;B[j]|=1<<i;
        }
        bool path=(B[0]>>5&1)&&(B[1]>>5&1)&&(B[1]>>4&1)&&(B[2]>>4&1)&&(B[2]>>3&1);
        if(safe(6)==path)return 2;
    }
    int nw;cin>>nw;
    while(nw--){
        for(int &a:Tadj)cin>>a;
        for(int k=0;k<4096;k++)if(pc(k)==5){
            bool cl=true;
            for(int z=k;z;z&=z-1){int i=ix(z);if((Tadj[i]&k)!=(k^(1<<i)))cl=false;}
            if(!cl)continue;
            int both=4095^k;
            for(int x=both;x;x=(x-1)&both){
                int y=both^x;
                if(pc(x)>5||pc(y)>5)continue;
                candidates++;
                copy(Tadj,Tadj+12,B);B[12]=x;B[13]=y;
                for(int i=0;i<12;i++){
                    if(x>>i&1)B[i]|=1<<12;
                    if(y>>i&1)B[i]|=1<<13;
                }
                for(int i=14;i<18;i++){
                    B[i]=(63<<12)^(1<<i);
                    B[12]|=1<<i;B[13]|=1<<i;
                }
                for(int i=0;i<14;i++)for(int j=i+1;j<14;j++){
                    for(int t=0,next=0;t<14;t++)ordr[t]=t==i?12:t==j?13:next++;
                    if(safe(14)){stages[0]++;insertD(14,0);}
                }
            }
        }
    }
    cout<<"row candidates "<<candidates<<"; safe orders with 0..4 twins:";
    for(auto x:stages)cout<<" "<<x;
    cout<<"\nfirst-triangle histogram:";
    for(int i=1;i<=19;i++)if(byfirst[i])cout<<" "<<i<<":"<<byfirst[i];
    cout<<"\nmaximal-p triangle histogram:";
    for(int i=1;i<=18;i++)if(byp[i])cout<<" "<<i<<":"<<byp[i];
    cout<<"\n";
    if(stages[4]){
        cout<<"BLUE";
        for(int i=0;i<18;i++){
            int y=0;for(int j=0;j<18;j++)if(first_adj[first_order[i]]>>first_order[j]&1)y|=1<<j;
            cout<<" "<<y;
        }cout<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'q.cpp').write_text(src)
    cc=shutil.which('g++') or shutil.which('clang++')
    assert cc
    subprocess.run([cc,'-O3','-std=c++17',str(d/'q.cpp'),'-o',str(d/'q')],check=True)
    data=str(len(words))+'\n'+'\n'.join(' '.join(map(str,w)) for w in words)
    out=subprocess.run([str(d/'q')],input=data,text=True,capture_output=True,check=True,
                       timeout=max(1,180-(monotonic()-start))).stdout
print(out,flush=True)

def cert(V,blue,k):
    E=tuple(combinations(V,2))
    r=sum(all(e not in blue for e in combinations(q,2)) for q in combinations(V,k))
    b=sum({(a,j),(h,j),(h,e),(c,e),(c,d)}<=blue for a,h,c,d,e,j in combinations(V,6))
    return hex(sum(1<<i for i,e in enumerate(E) if e not in blue)),len(blue),r,b
for line in out.splitlines():
    if line.startswith("BLUE "):
        a=list(map(int,line.split()[1:]))
        bl={e for e in combinations(range(18),2) if a[e[0]]>>e[1]&1}
        z=cert(range(18),bl,4)
        assert z[1:]==(58,0,0)
        print("18-vertex neighbourhood ONLY:",z,flush=True)

# Final direct 25-vertex attempt: exact budget via the two exact peeling
# deficit counters. For minimum seven there are only 1, 3 or 5 excess
# incidences globally; encode this on exact unary vertex degrees.
# Use the separated-triangle lemma in both directions. No previously
# reported p-range is needed: the branch labelled ALL is unrestricted.
class Full:
    def __init__(self):
        self.p=IDPool(); self.T=self.p.id(); self.F=-self.T
        self.C=[[self.T]]; self.mem={}
        V=self.V=tuple(range(1,26)); E=tuple(combinations(V,2))
        B=self.B={e:self.p.id() for e in E}
        def red(q): return self.AND(-B[e] for e in combinations(q,2))
        for q in combinations(V,5): self.cl(*(B[e] for e in combinations(q,2)))
        def step(X,d,base):
            Y={}
            a=int(d[0]=='c')
            for i in V:
                line=[e for e in E if e[a]==i]
                if d[1]=='-': line.reverse()
                w=self.F
                for e in line:
                    Y[e]=self.AND([base[e],w])
                    w=self.OR([w,X[e]])
            return Y
        X=B
        for d in ('r+','c-','r+'): X=step(X,d,B)
        W=X
        for (i,j),w in W.items():
            for a in range(1,i): self.cl(-w,-B[a,j])
        self.defs=[]
        for dirs in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
            X=B; ss=[]
            for h,d in enumerate(dirs):
                a=int(d[0]=='c')
                ss.extend(self.OR(X[e] for e in E if e[a]==i) for i in V)
                if h<3:X=step(X,d,X)
            ss=[s for s in ss if s!=self.F]
            assert len(ss)==90
            # Keep just the first three unary deficit levels.
            self.defs.append(self.unary([-s for s in ss],3))
            self.cl(-self.defs[-1][2])
        triL={0:self.F}; triR={26:self.F}; K=self.F; later=self.F; self.pb={}
        tris={q:red(q) for q in combinations(V,3)}
        for t in V:
            triL[t]=self.OR([triL[t-1],*(x for q,x in tris.items() if q[-1]==t)])
            K=self.OR([K,*(red(q+(t,)) for q in combinations(V[:t-1],3))])
            H={j:self.OR(W[b,j] for b in range(t+1,j)) for j in V if j>t}
            for h in H.values(): self.cl(-K,-h)
            for i,j in combinations(H,2):self.cl(-triL[t],-H[i],-H[j],B[i,j])
            self.bound(list(H.values()),5,[triL[t]])
        for t in reversed(V):
            triR[t]=self.OR([triR[t+1],*(x for q,x in tris.items() if q[0]==t)])
            loc=self.OR(red((t,)+q) for q in combinations(V[t:],3))
            self.pb[t]=self.AND([loc,-later])
            later=self.OR([later,loc])
        self.cl(later)
        self.cl(triL[12]);self.cl(triR[14])
        # Every triangle-free 12-set is incompatible with a separated
        # red triangle. Use all 12-sets obtained by deleting one vertex
        # from a consecutive 13-set, including both end windows.
        for i in range(13):
            domain=V[i:i+13]
            for a in domain:
                w=tuple(b for b in domain if b!=a)
                present=self.OR(tris[q] for q in combinations(w,3))
                self.cl(-triL[w[0]-1],present)
                self.cl(-triR[w[-1]+1],present)
        deg=[self.unary([B[e] for e in E if i in e],17) for i in V]
        for ds in deg:
            self.cl(ds[5]);self.cl(-ds[16])
        self.min7=self.AND(ds[6] for ds in deg)
        # When min degree >=7 the tokens above level 7 sum to 2m-175.
        tokens=[ds[k] for ds in deg for k in range(7,16)]
        exc=self.unary(tokens,6)
        self.mb={}
        for m in (88,89,90):
            u=self.mb[m]=self.p.id()
            for ds in self.defs:
                for k,v in enumerate(ds,1):self.cl(-u,v if k<=90-m else -v)
            for ds in deg:
                self.cl(-u,-ds[m-74])  # degree >=m-74+1 is impossible.
            for k,v in enumerate(exc,1):
                self.cl(-u,-self.min7,v if k<=2*m-175 else -v)
        self.cl(*self.mb.values())

    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return
        a.discard(self.F);self.C.append(sorted(a,key=abs))
    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return self.T
        a.discard(self.F)
        if not a:return self.F
        if len(a)==1:return a.pop()
        k=tuple(sorted(a))
        if k not in self.mem:
            z=self.mem[k]=self.p.id()
            self.C.append([-z,*k]); self.C.extend([[z,-i] for i in k])
        return self.mem[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def unary(self,x,k):
        a=[self.F]*k
        for v in x:
            a=[self.OR([old,self.AND([v,prior])]) for old,prior in zip(a,[self.T]+a)]
        return a
    def bound(self,x,k,guards=()):
        k-=x.count(self.T);x=[v for v in x if abs(v)!=self.T]
        if k>=len(x):return
        if k<0:self.cl(*(-g for g in guards));return
        self.C.extend([*[-g for g in guards],*q] for q in
                      CardEnc.atmost(x,k,vpool=self.p,encoding=EncType.seqcounter).clauses)

f=Full()
def attempt(label,units,budget):
    C=f.C+[[u] for u in units]
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        res=s.solve_limited()
        if res is True:
            pos=set(s.get_model())
            z=cert(f.V,{e for e,v in f.B.items() if v in pos},5)
            assert z[2:]==(0,0)
            print("25-VERTEX WITNESS",label,z,flush=True)
            raise SystemExit
        if res is False:
            print("checked 25-vertex UNSAT",label,"RUP",rup(C,s.get_proof() or []),flush=True)
        else:
            print("UNKNOWN",label,flush=True)
        return res

print("full 25-vertex formula",len(f.C),"clauses",f.p.top,"variables",flush=True)
resolved=set()
for m in (90,88,89):
    for d in (7,6):
        if monotonic()-start>235:break
        u=[f.mb[m],f.min7 if d==7 else -f.min7]
        if attempt((m,d,'ALL p'),u,85000) is False:resolved.add((m,d))
for p in (17,8,16,9,15,10,14,11,13,12):
    if monotonic()-start>245:break
    attempt(('all remaining budgets and degrees','p',p),[f.pb[p]],22000)
print("remaining full (blue budget, minimum degree) branches:",
      sorted({(m,d) for m in (88,89,90) for d in (6,7)}-resolved),flush=True)
```
