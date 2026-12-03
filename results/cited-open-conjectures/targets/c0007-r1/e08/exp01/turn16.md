```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import subprocess

# Degree-six root v: A=N_red(v) has 18 vertices and C=N_blue(v)
# has six. First apply the SAME decomposition inside A. The local
# minimum is 5 or 6 (13 red neighbours impossible; 63 blue edges
# impossible). Project the four-credit bound onto A union EVERY
# subset of C, both with and without the root. Keep the integer
# cross degrees, not a fractional cut-size estimate.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P=array<int,6>;
int pc(int x){return __builtin_popcount((unsigned)x);}
struct G{
    int b,red[6]{},e,cl[64]{},blue[64]{},deg[6]{};
    vector<P> aut;
    G(int n,int mask,vector<int>&seen): b(n){
        int l=0;
        for(int i=0;i<b;i++)for(int j=i+1;j<b;j++,l++)
            if(mask>>l&1)red[i]|=1<<j,red[j]|=1<<i;
        P p={0,1,2,3,4,5};
        do{
            int h=0;
            for(int i=0,s=0;i<b;i++)for(int j=i+1;j<b;j++,s++)
                if(red[p[i]]>>p[j]&1)h|=1<<s;
            seen[h]=1;if(h==mask)aut.push_back(p);
        }while(next_permutation(p.begin(),p.begin()+b));
        for(int s=1;s<(1<<b);s++){
            int i=__builtin_ctz(s),u=s&(s-1);
            cl[s]=max(cl[u],1+cl[u&red[i]]);
            blue[s]=blue[u]+pc(u&~red[i]);
        }
        e=blue[(1<<b)-1];for(int i=0;i<b;i++)deg[i]=b-1-pc(red[i]);
    }
};
struct Result{
    int minE=999,maxE=-1;unsigned long long count=0;
    set<int> inside,sat_edges,mins;
};
map<pair<int,int>,Result> tab;
vector<G> cat[7];
void search(int n,int K,int b,int eA,int lo,int hi,int mode,int minA){
    int a=n-1-b,bc=1<<b;
    for(const G &g:cat[b]){
        if(b+eA+g.e>hi || g.cl[bc-1]>=K)continue;
        bool bad=false;
        for(int s=1;s<bc;s++)
            if(pc(s)==5 && !g.cl[0] && g.blue[s]==10)bad=true;
        if(bad)continue; // a blue five-clique in C joins its blue root
        int x[6]{},sums[64]{},cap[64]{},need[64]{},l[6]{},h[6]{};
        for(int s=1;s<bc;s++){
            int m=a+pc(s),k=K-g.cl[s];
            int mx=k==1?0:k==2?5:k==3?(mode?11:12):18;
            need[s]=max(0,a-mx);
            cap[s]=4*m-10+min(0,4-pc(s))-eA-g.blue[s];
        }
        for(int i=0;i<b;i++){
            l[i]=max(0,b-1-g.deg[i]); // root chosen at minimum blue degree
            h[i]=min(a,cap[1<<i]);
        }
        auto go=[&](auto&&self,int i,int sum)->void{
            if(i==b){
                int total=b+eA+g.e+sum;
                if(total<lo || total>hi || total*2<n*b || 2*eA+sum<a*b)return;
                for(auto &p:g.aut){
                    int j=0;while(j<b&&x[j]==x[p[j]])j++;
                    if(j<b&&x[j]>x[p[j]])return;
                }
                auto &r=tab[{total,b}];
                r.minE=min(r.minE,total);r.maxE=max(r.maxE,total);r.count++;
                r.inside.insert(eA);r.sat_edges.insert(g.e);r.mins.insert(minA);
                return;
            }
            int future=0;for(int j=i+1;j<b;j++)future+=l[j];
            for(x[i]=l[i];x[i]<=h[i]&&sum+x[i]+future+b+eA+g.e<=hi;x[i]++){
                bool ok=true;
                for(int s=0;s<(1<<i);s++){
                    int z=s|(1<<i);sums[z]=sums[s]+x[i];
                    if(sums[z]<need[z]||sums[z]>cap[z]){ok=false;break;}
                }
                if(ok)self(self,i+1,sum+x[i]);
            }
        };
        go(go,0,0);
    }
}
int main(){
    for(int b:{5,6}){
        vector<int> seen(1<<(b*(b-1)/2));
        for(int m=0;m<int(seen.size());m++)if(!seen[m])cat[b].emplace_back(b,m,seen);
    }
    for(int mode=0;mode<=1;mode++){
        tab.clear();
        // Mode 1 assumes no red-triangle-free 12-set anywhere in the
        // 25-vertex graph. In particular b=5 inside A is then impossible.
        if(!mode)for(int e:{37,38})search(18,4,5,e,45,62,mode,0);
        for(int e=29;e<=34;e++)search(18,4,6,e,54,62,mode,0);
        auto local=tab;
        printf("mode=%d 18-vertex (budget,min degree,relaxed types):",mode);
        for(auto &[key,r]:local)printf(" (%d,%d,%llu)",key.first,key.second,r.count);
        puts("");
        tab.clear();
        for(auto &[key,r]:local)search(25,5,6,key.first,88,90,mode,key.second);
        for(int e:{90,89,88}){
            auto &r=tab[{e,6}];
            printf("mode %d budget %d relaxed root types (including choice of local min degree) %llu; e(A):",
                   mode,e,r.count);
            for(int a:r.inside)printf(" %d",a);
            printf("; e(C):");for(int a:r.sat_edges)printf(" %d",a);
            printf("; local min:");for(int a:r.mins)printf(" %d",a);
            puts("");
        }
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'profile.cpp';exe=Path(d)/'profile'
    p.write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
    print(subprocess.check_output([str(exe)],text=True),end='',flush=True)

# Finish the remaining degree-seven profile tests. All three live
# profiles have only pair connectors. Test EVERY low red K4 extending
# two of the current anchors, not just a one-vertex replacement.
# For fixed i,j the other two anchors u,v split each of the four
# incidence classes. Their two marginal blue counts must be projections
# of the SAME permitted signature, and no outsider sees three anchors.
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
V=range(25);P=range(4);E=list(combinations(V,2))
ren=[[sum(1<<p[i] for i in P if b>>i&1) for b in range(16)] for p in permutations(P)]
profiles=[]
for m in (5,6,7):
    for W in combinations_with_replacement([s for s in range(16) if s.bit_count()>=2],m):
        p=tuple(7-sum(s>>i&1 for s in W) for i in P)
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        if W==min(tuple(sorted(tr[b] for b in W)) for tr in ren):profiles.append((W,p))

class F:
    def __init__(self):self.n=1;self.cs=[[1]];self.oc={};self.dc={}
    def new(self):self.n+=1;return self.n
    def add(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return
        self.cs.append(sorted(a,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.oc:
            v=self.oc[key]=self.new()
            self.cs.append([-v,*key]);self.cs.extend([v,-i] for i in key)
        return self.oc[key]
    def AND(self,*ls):return -self.OR(*(-v for v in ls))
    def ge(self,ls,k):
        ls=tuple(sorted(ls));k-=ls.count(1);ls=tuple(v for v in ls if abs(v)>1)
        if k<=0:return 1
        if k>len(ls):return -1
        if k==1:return self.OR(*ls)
        if k==len(ls):return self.AND(*ls)
        key=(ls,k)
        if key not in self.dc:
            self.dc[key]=self.OR(self.ge(ls[:-1],k),self.AND(ls[-1],self.ge(ls[:-1],k-1)))
        return self.dc[key]
    def eq(self,ls,k):return self.AND(self.ge(ls,k),-self.ge(ls,k+1))
    def cap(self,ls,k,g=1):
        ls=list(ls);k-=ls.count(1);a=[v for v in ls if abs(v)>1]
        if g==-1 or k>=len(a):return
        if k<0:self.add(-g);return
        if not k:
            for v in a:self.add(-g,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.cs.extend(c if g==1 else [-g,*c] for c in f.clauses)
    def x(self,i,j):return self.X[min(i,j),max(i,j)]
    def clique(self,k,col):
        def rec(q,can):
            if len(q)==k:
                self.add(*(col*self.X[p] for p in combinations(q,2)));return
            for t,a in enumerate(can):
                if len(q)+len(can)-t<k:break
                rec(q+(a,),[b for b in can[t+1:] if col*self.x(a,b)!=1])
        rec((),list(V))

def build(ix,live):
    f=F();W,p=profiles[ix];ty=[0]*4+[1<<i for i in P for _ in range(p[i])]+list(W)
    f.X={}
    for i,j in E:
        if i<4:f.X[i,j]=1 if ty[j]>>i&1 else -1
        elif ty[i]==ty[j] and ty[i].bit_count()==1:f.X[i,j]=1
        else:f.X[i,j]=f.new()
    x=f.x;flags=[]
    for i in V:
        if i<4:flags.append([]);continue
        row=[x(i,j) for j in V if i!=j]
        f.cap([-v for v in row],17);f.cap(row,12)
        flags.append([f.ge(row,7+k) for k in range(1,6)])
    fs=sum(flags,[]);f.cap(fs,5);f.cap([-v for v in fs],len(fs)-5)
    hi=[a[0] if a else -1 for a in flags]
    for i,j in E:
        g=x(i,j)
        if g==1:continue
        z=[f.AND(x(i,k),x(j,k)) for k in V if k not in (i,j)]
        pen=[-v for v in flags[i]+flags[j]]
        f.cap(z+pen,2+len(pen),-g)
    sig=set()
    for k in live:
        w,p=profiles[k];L=list(w)+[1<<i for i in P for _ in range(p[i])]
        assert all(m.bit_count()<=2 for m in L)
        for tr in ren:
            c=Counter(tr[m] for m in L);sig.add(tuple(c[i] for i in range(16)))
    for i,j in combinations(P,2):
        groups=[[] for _ in range(4)]
        for k in V:
            if k not in (i,j):groups[(x(i,k)==1)+2*(x(j,k)==1)].append(k)
        T=groups[0]
        L=[x(a,b) for a,b in combinations(T,2)]
        f.add(f.ge(L,{9:16,10:20,11:29}[len(T)]));f.cap(L,4*len(T)-10)
        patterns=set()
        for s in sig:
            if all(len(G)-(2 if m==0 else 0)==sum(s[m+a] for a in (0,4,8,12))
                   for m,G in enumerate(groups)):
                patterns.add((tuple(s[m+4]+s[m+12] for m in range(4)),
                              tuple(s[m+8]+s[m+12] for m in range(4))))
        marg={}
        for u in T:
            f.add(f.ge([x(u,k) for k in T if k!=u],len(T)-6))
            for vec in {v for a in patterns for v in a}:
                marg[u,vec]=f.AND(*(f.eq([x(u,k) for k in G if k!=u],t) for G,t in zip(groups,vec)))
        for u,v in combinations(T,2):
            gate=f.AND(-hi[u],-hi[v],-x(u,v))
            f.add(-gate,*(f.AND(marg[u,a],marg[v,b]) for a,b in patterns))
            for k in groups[1]+groups[2]:f.add(-gate,-x(u,k),-x(v,k))
            for k in groups[3]:
                f.add(-gate,-x(u,k));f.add(-gate,-x(v,k))
    for i in P:
        T=[a for a in V if a!=i and x(i,a)==-1]
        for a,b in combinations(T,2):
            if x(a,b)!=1:
                f.cap([f.AND(-x(a,k),-x(b,k)) for k in T if k not in (a,b)],5,-x(a,b))
    f.clique(5,1);f.clique(6,-1)
    for i in range(4,24):
        j=i+1
        if ty[i]!=ty[j]:continue
        eq=1
        for k in V:
            if k in (i,j):continue
            a,b=x(i,k),x(j,k)
            if a==b:continue
            f.add(-eq,-a,b);eq=f.AND(eq,-f.AND(a,-b),-f.AND(-a,b))
    return f,hi,sig

def rup(cs,proof,stop):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        count=0
        for line in list(proof or [])+['0']:
            if line.startswith('d'):continue
            if count%512==0 and monotonic()>stop:return None
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-v for v in c])
            if ok:return None
            count+=1
            if not c:return count
            ck.add_clause(c)

stop=monotonic()+254
live={15,16,17}
for seq,ix in enumerate((15,16,17)):
    f,hi,sig=build(ix,live)
    deadline=monotonic()+max(0,stop-monotonic())/(3-seq)
    status='UNKNOWN';steps=cuts=0
    while monotonic()<deadline:
        with Solver(name='g4',bootstrap_with=f.cs,with_proof=True) as s:
            ans=None
            while ans is None and monotonic()<deadline:
                s.conf_budget(3000);ans=s.solve_limited()
            if ans is None:break
            if ans is False:
                steps=rup(f.cs,s.get_proof(),stop)
                if steps:status='RUP checked';live.remove(ix)
                else:status='unchecked UNSAT'
                break
            pos=set(s.get_model())
            B=[sum(1<<j for j in V if j!=i and f.x(i,j) in pos) for i in V]
            assert min(map(int.bit_count,B))==7 and sum(map(int.bit_count,B))==180
        extra=[]
        for q in combinations([i for i in V if B[i].bit_count()==7],4):
            if any(B[i]>>j&1 for i,j in combinations(q,2)):continue
            ty={k:sum(1<<b for b,i in enumerate(q) if B[i]>>k&1) for k in V if k not in q}
            counts=Counter(ty.values())
            if tuple(counts[i] for i in range(16)) in sig:continue
            selected=list(ty)
            for k in list(selected):
                counts[ty[k]]-=1
                if any(all(m[h]>=v for h,v in counts.items()) for m in sig):counts[ty[k]]+=1
                else:selected.remove(k)
            extra.append([*(hi[i] for i in q),*(f.X[p] for p in combinations(q,2)),
                          *(-f.x(i,k) if B[i]>>k&1 else f.x(i,k) for i in q for k in selected)])
        if not extra:
            print("unordered candidate only",ix,[hex(v) for v in B],flush=True)
            status='unordered model';break
        for c in extra:f.add(*c)
        cuts+=len(extra)
    print("90 delta=7",ix,status,"RUP",steps,"cuts",cuts,flush=True)
print("remaining degree-seven profiles at 90:",sorted(live),flush=True)
```
