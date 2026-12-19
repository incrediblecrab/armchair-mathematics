```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx

start = monotonic()
library = [int(x,16) for x in """
1eccc71fc0804068211c87cd018406200ff4139
1ecf9042488698260a1a124022d13cc490e11ed
1ecf904249309850c2189240239139c490e11cd
1ecf904249309850c2189240239139c490e11cf
1ecf904249309850c2189240639039c490e11cf
1ecf904286489810e4c5122021b13d4488e10dd
1ecf9042864898260a1c126021d13cc488e10ed
1ecf914249309850c2189240239139c490e11cd
1ecf944249309850c2189240239139c490e11cd
1f4c766025188c5843088940139299c250e09cd
1fbc2128525386218a80079c072500e0396a01f
1fc45c2246478c230a80071c072500e0396a41f
1fc45c2246478c230a80071c072500e0796a01f
""".split()]
V = range(18)
E = list(C(V,2))
def graph(h):
    B = [0]*18
    G = nx.Graph()
    G.add_nodes_from(V)
    for k,(i,j) in enumerate(E):
        if h>>k&1:
            B[i] |= 1<<j
            B[j] |= 1<<i
            G.add_edge(i,j)
    assert not any(all(not (B[i]>>j&1) for i,j in C(S,2)) for S in C(V,4))
    assert not any((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1
                   for a,b,c,d,e,f in C(V,6))
    return G,B

types = []
wing = []
for hi,h in enumerate(library):
    G,B = graph(h)
    aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    done = set()
    for v in V:
        if v in done or B[v].bit_count()!=6:
            continue
        done.update(f[v] for f in aut)
        T = [x for x in V if x!=v and not B[v]>>x&1]
        N = [x for x in V if B[v]>>x&1]
        H = G.subgraph(T).copy()
        for k,(rep,_) in enumerate(types):
            gm = nx.isomorphism.GraphMatcher(H,rep)
            if gm.is_isomorphic():
                p = gm.mapping
                break
        else:
            k = len(types)
            p = {x:i for i,x in enumerate(T)}
            rep = nx.relabel_nodes(H,p)
            autos = [tuple(f[j] for j in range(11)) for f in nx.isomorphism.GraphMatcher(rep,rep).isomorphisms_iter()]
            types.append((rep,autos))
        internal = tuple(sum(1<<j for j,y in enumerate(N) if B[x]>>y&1) for x in N)
        masks = tuple(sum(1<<p[y] for y in T if B[x]>>y&1) for x in N)
        wing.append((k,hi,v,internal,masks))

@lru_cache(None)
def images(k,m):
    return tuple(sum(1<<p[j] for j in range(11) if m>>j&1) for p in types[k][1])

@lru_cache(None)
def privaut(rows):
    return [p for p in permutations(range(6))
            if all((rows[i]>>j&1)==(rows[p[i]]>>p[j]&1) for i,j in C(range(6),2))]

variants = []
for k,hi,v,rows,m in wing:
    ap = privaut(rows)
    var = {min(tuple(a[j] for j in p) for p in ap) for a in zip(*(images(k,t) for t in m))}
    assert var
    variants.append(sorted(var))
print("rooted 18-wing types",len(wing),"core types",len(types),
      "11-core edges/rooted wings",sorted(Counter(types[k][0].number_of_edges() for k,*_ in wing).items()),
      "relative core alignments after private group automorphisms",sum(map(len,variants)),flush=True)

# The two red degree-six anchors have eleven common red neighbours T,
# so their two blue neighbourhoods L,R are disjoint. Both 18-wings are
# fixed. Every unfixed edge is in L x R. For each cross-spanning red
# five-set, its clause is exactly the rectangle of its cross pairs.
# Enumerate only minimal hitting sets, at both budgets. Check every
# surviving graph against all 53130 five-sets via a separate clique search.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Row=array<int,25>;
int wt(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
int pop(U x){return __builtin_popcountll(x);}
U low(U x){return x&-x;}
struct Wing{int k,h,root,inside[6],m[6],e; vector<array<int,6>> variants;};
struct Core{int B[11],redmax[2048],e;};
vector<Core> T;
vector<Wing> W;
struct Counts{long long overlays=0,search=0,hits=0,deg=0,priv=0,anchor=0;};
map<array<int,4>,Counts> counts;
int record=0;
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool clique(const Row& B,int S,int k){
    if(!k)return true;
    while(wt(S)>=k){int v=lo(S);S^=v;if(clique(B,S&B[ix(v)],k-1))return true;}
    return false;
}
struct Solve{
    Core& t;Wing &a,&b;const array<int,6>& var;
    int ls[64]{},rs[64]{},lm[64]{},rm[64]{},needL[6]{},needR[6]{},cap;
    Counts *st[2];int budgets[2];vector<U> clauses;
    Row base{};
    Solve(Core& t,Wing& a,Wing& b,const array<int,6>& v):t(t),a(a),b(b),var(v){}
    void leaf(U x){
        int n=pop(x);
        int e=a.e+b.e-t.e+n;
        if(e!=89&&e!=90)return;
        auto& c=*st[e-89];
        U witness=0;
        for(U cl:clauses){U h=cl&x;if(!(h&(h-1)))witness|=h;}
        if(witness!=x)return;
        c.hits++;
        Row B=base,R{};
        for(U q=x;q;q^=low(q)){
            int k=__builtin_ctzll(q);edge(B,12+k/6,19+k%6);
        }
        int d[25]{},d6=0,tot=0;bool valid=true;
        for(int i=0;i<25;i++){
            d[i]=wt(B[i]);tot+=d[i];if(d[i]<6)valid=false;
            if(d[i]==6)d6|=1<<i;
            R[i]=((1<<25)-1)^B[i]^(1<<i);
        }
        assert(tot==2*e&&!clique(R,(1<<25)-1,5));
        if(!valid)return;
        for(int q=d6;q;q^=lo(q))if(!(B[ix(q)]&d6))return;
        c.deg++;
        for(int i=0;i<25;i++)for(int q=B[i]&((1<<i)-1);q;q^=lo(q))
            if(!clique(R,R[i]&R[ix(q)],3))return;
        c.priv++;
        // Enumerate all minimum-weight red K4s, not just the two roots.
        int s=100; bool marked=false;
        for(int i=0;i<25;i++)for(int z=R[i]&((1<<i)-1);z;z^=lo(z)){
            int j=ix(z),p=R[i]&R[j]&((1<<j)-1);
            for(int q=p;q;q^=lo(q)){
                int k=ix(q);
                for(int r=p&R[k]&((1<<k)-1);r;r^=lo(r)){
                    int l=ix(r),v=d[i]+d[j]+d[k]+d[l];
                    bool both=((1<<i|1<<j|1<<k|1<<l)&(1<<11|1<<18))==(1<<11|1<<18);
                    if(v<s){s=v;marked=both;}else if(v==s)marked|=both;
                }
            }
        }
        if(!marked||s<26||s>28)return;
        c.anchor++;
        if(record++<32){
            cout<<"G "<<s<<" "<<e;for(int z:B)cout<<" "<<z;cout<<"\n";
        }
    }
    void dfs(U x,U banned){
        int left=cap-pop(x);
        U g=0,disjoint=0;
        int n=37,pack=0;
        for(U h:clauses)if(!(h&x)){
            U f=h&~banned;if(!f)return;
            int k=pop(f);if(k<n){n=k;g=f;}
            if(!(f&disjoint)){disjoint|=f;if(++pack>left)return;}
        }
        if(!g){leaf(x);return;}
        if(!left)return;
        for(U q=g;q;q^=low(q)){
            U v=low(q);dfs(x|v,banned);banned|=v;
        }
    }
    void run(){
        int baseline=a.e+b.e-t.e;cap=90-baseline;
        for(int f=0;f<2;f++){
            st[f]=&counts[{t.e,a.e,b.e,89+f}];
            if(baseline<=89+f)st[f]->overlays++;
        }
        if(cap<0)return;
        // Exact degree lower bound on each side before any order test.
        int dl=0,dr=0;
        for(int i=0;i<6;i++){
            dl+=max(0,5-wt(a.inside[i])-wt(a.m[i]));
            dr+=max(0,5-wt(b.inside[i])-wt(var[i]));
        }
        // Keep degree filtering after minimal blocker enumeration.
        // This is a safe overlay shortcut because cap counts ALL cross edges.
        for(int f=0;f<2;f++)if(baseline+max(dl,dr)<=89+f)st[f]->search++;
        if(max(dl,dr)>cap)return;
        ls[0]=rs[0]=1;
        for(int h=1;h<64;h++){
            int v=ix(h),r=h^lo(h);
            ls[h]=ls[r]&&!(r&a.inside[v]);rs[h]=rs[r]&&!(r&b.inside[v]);
            lm[h]=lm[r]|a.m[v];rm[h]=rm[r]|var[v];
        }
        vector<U> raw;
        for(int l=1;l<64;l++)if(ls[l])
        for(int r=1;r<64;r++)if(rs[r]){
            int k=5-wt(l)-wt(r);
            if(k<0||t.redmax[2047&~(lm[l]|rm[r])]<k)continue;
            U rect=0;for(int q=l;q;q^=lo(q))rect|=U(r)<<(6*ix(q));
            raw.push_back(rect);
        }
        sort(raw.begin(),raw.end(),[](U x,U y){return pop(x)!=pop(y)?pop(x)<pop(y):x<y;});
        for(U h:raw){
            bool skip=false;
            for(U q:clauses)if((q&h)==q){skip=true;break;}
            if(!skip)clauses.push_back(h);
        }
        for(int i=0;i<11;i++)base[i]=t.B[i];
        for(int i=0;i<6;i++){
            edge(base,11,12+i);edge(base,18,19+i);
            for(int j=0;j<i;j++){
                if(a.inside[i]>>j&1)edge(base,12+i,12+j);
                if(b.inside[i]>>j&1)edge(base,19+i,19+j);
            }
            for(int q=a.m[i];q;q^=lo(q))edge(base,12+i,ix(q));
            for(int q=var[i];q;q^=lo(q))edge(base,19+i,ix(q));
        }
        dfs(0,0);
    }
};
int main(){
    int n;cin>>n;T.resize(n);
    for(auto& t:T){
        for(int& h:t.B){cin>>h;t.e+=wt(h);}t.e/=2;
        for(int s=1;s<2048;s++){
            int v=ix(s),r=s^lo(s);
            t.redmax[s]=max(t.redmax[r],1+t.redmax[r&~t.B[v]]);
            assert(t.redmax[s]<=2);
        }
    }
    cin>>n;W.resize(n);
    for(auto& w:W){
        cin>>w.k>>w.h>>w.root>>w.e;
        for(int& h:w.inside)cin>>h;for(int& h:w.m)cin>>h;
        int k;cin>>k;w.variants.resize(k);
        for(auto& a:w.variants)for(int& h:a)cin>>h;
    }
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(W[i].k==W[j].k){
        // Fix one alignment of the first wing; enumerate the entire orbit
        // of the second, modulo only permutations of its six private vertices.
        int x=i,y=j;if(W[x].variants.size()<W[y].variants.size())swap(x,y);
        for(auto& h:W[y].variants)Solve(T[W[x].k],W[x],W[y],h).run();
    }
    for(auto& [key,v]:counts){
        cout<<"S";for(int t:key)cout<<" "<<t;
        cout<<" "<<v.overlays<<" "<<v.search<<" "<<v.hits<<" "<<v.deg<<" "<<v.priv<<" "<<v.anchor<<"\n";
    }
}
'''
data=[str(len(types))]
for T,_ in types:
    data.append(" ".join(str(sum(1<<j for j in T[i])) for i in range(11)))
data.append(str(len(wing)))
for (k,hi,v,row,m),var in zip(wing,variants):
    data.append(" ".join(map(str,(k,hi,v,library[hi].bit_count(),*row,*m,len(var)))))
    data.extend(" ".join(map(str,p)) for p in var)
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"rectangles")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    ans=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=185)
summary=defaultdict(Counter)
examples=[]
for line in ans.stdout.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="G":
        examples.append(z)
    else:
        t,l,r,e,*c=z
        for key,x in zip(("overlays","degree-budget-feasible","minimal blockers","degree-six constraints",
                          "globally minimal","both anchors in minimum K4"),c):
            summary[t,min(l,r),max(l,r),e][key]+=x
print("11-common-red overlays of two catalogued <=59 wings (both must have an internal degree-five vertex)")
for key,c in sorted(summary.items()):
    print(key,dict(c))
print("first globally minimal marked candidates (s, budget, 25 blue rows)",examples[:4],
      "elapsed",round(monotonic()-start,2))
```
