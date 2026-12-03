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
1ade31460a0b05ee02501c8c03a420e01d6861f
1ade31b89c0904c13a101cc401e420e00f6851f
1ade31b89c0904c13a101cc401e420e01f6841f
1ade31b89c0904c13a101ce401e420e00f6841f
1ade31bc8c0904c13a10003d0c3398a00fc841f
1ade31bc8c0905c13a101cc401e420e00f6841f
1e4cf863384a21485a100ee401e420e00f6841f
1e4cf8633c4221485a100ec401e420e00f6851f
1e4cf8633c4221485a100ec401e420e01f6841f
1e4cf8633c4221487a100ec401e420e00f6841f
1eccc71fc08040501d0411c501c0f9c00ff411b
1eccc71fc08040501d0420388e60f8a00ff4117
1eccc71fc0804068220311c83e5406800ff413d
1eccc71fc0814068211c87cd018406200ff4139
1eccc71fc0824068211c87cd018406200ff4139
1eccc71fc0c04068211c87cd018406200ff4139
1eccc7e0883c40a8411ad08d02840a2017e1eb9
1eccf89ccc4120c83a100ec401e420e00f6841f
1eccf89ec44120c83a100ec401e420e00f6841f
1ecf1498323342290126d20d0884222047e1bb9
1ecf90424886436604c0924022713e4490e11fd
1ecf9042488698260a1a124022d13cc490e11ef
1ecf9042488698260a1a124062d03cc490e11ef
1ecf9042864843a604c0922023713e4488e10fd
1ecf9042864843a604c0926021713e4488e10fd
1ecf9042864843a604c4922021713e4488e10fd
1ecf9042864843e604c0922021713e4488e10fd
1ecf904286489810e4c5122021b13d4488e10df
1ecf904286489810e4c5122061b03d4488e10df
1ecf9042864898260a1c122023d13cc488e10ef
1ecf9042864898260a1c122063d03cc488e10ef
1ecf9042864898260a1c126021d13cc488e10ef
1ecf9042864898260a1c126061d03cc488e10ef
1ecf9042864898260a1c922021d13cc488e10fd
1ecf90428687242604c0927020f13e4484e107d
1ecf90428687242604c4923020f13e4484e107d
1ecf90428687242604c6921020f13e4484e107d
1ecf9042873043c904c2121821713b4482e10bd
1ecf904287309849009ca1c421c241e10e64937
1ecf9142488698260a1a124022d13cc490e11ed
1ecf914249309850c2189240239139c490e11cf
1ecf914249309850c2189240639039c490e11cf
1ecf914286489810e4c5122021b13d4488e10dd
1ecf9142864898260a1c126021d13cc488e10ed
1ecf924286489810e4c5122021b13d4488e10dd
1ecf9442488698260a1a124022d13cc490e11ed
1ecf944249309850c2189240239139c490e11cf
1ecf944249309850c2189240639039c490e11cf
1ecf944286489810e4c5122021b13d4488e10dd
1ecf9442864898260a1c126021d13cc488e10ed
1ecfa69a808140c90087858890740ec162e483d
1ecfa69a808140c90087a0742c4241e1626483f
1ee66cce642110c4391026c401e220e00f6441f
1ef364244a4b92248a400b9c072480e0396901f
1ef49a22464794250a400b1c072480e0396941f
1ef49a22464794250a400b1c072480e0796901f
1f4c630e1fa06024108e83ed8086022407f20b9
1f4c766024c28c230b0a094012d29cc250e09ed
1f4c766025188c5843088940139299c250e09cf
1f4c766025188c5843088940339219c250e09cf
1f4c7660c2248c186465092011b29d4248e08dd
1f4c7660c2248c230b0c096011d29cc248e08ed
1fbc21290c522961a28007cc05a500e02d6a11f
1fbc21290c522961a28007cc05a500e03d6a01f
1fbc21865051870a728007d4036500e01b6a01f
1fbc2186510f288a3a8007a402e500e0176a01f
1fc45c8c444522e34280078c03a500e01d6a61f
1fc45c8c444522e34280078c03a500e03d6a41f
1fc45c8c444522e34280078c03a500e05d6a21f
1fc45c8c444522e34280078c03a500e07d6a01f
1fc45c8c444522e34280078c07a500e05d6a01f
1fc463501fe02054628c903004f0ea440ce027d
1fc463701e422143e10b680001b509600dea12f
1fc46370424321e38a80078c03a500e01d6a21f
1fc46370424321e38a80078c03a500e03d6a01f
1fc463711e4221485a8007c401e500e00f6a11f
1fc463711e4221485a8007c401e500e01f6a01f
1fc463711e4221487a8007c401e500e00f6a01f
1fcba2244a4b8a228a80079c072500e0396a01f
1fcc5c2246478c230a80071c072500e0396a41f
1fcc5c2246478c230a80071c072500e0796a01f
1fcc63711e4221485a8007c401e500e00f6a01f
""".split()]
assert Counter(h.bit_count() for h in library)=={58:1,59:12,60:82}
types=[]
lookup=defaultdict(list)
wings=[]
for h in library:
    G=nx.Graph()
    G.add_nodes_from(range(18))
    G.add_edges_from(p for i,p in enumerate(C(range(18),2)) if h>>i&1)
    B=[sum(1<<j for j in G[i]) for i in G]
    assert not any(all(not(B[i]>>j&1) for i,j in C(S,2)) for S in C(range(18),4))
    assert not any((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1
                   for a,b,c,d,e,f in C(range(18),6))
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    done=set()
    for root in G:
        if len(G[root])!=6 or root in done:
            continue
        done.update(p[root] for p in aut)
        N=sorted(G[root])
        H=G.subgraph(set(G)-set(N)-{root})
        sig=tuple(sorted((H.degree(v),tuple(sorted(H.degree(x) for x in H[v]))) for v in H))
        for k in lookup[sig]:
            gm=nx.isomorphism.GraphMatcher(H,types[k][0])
            if gm.is_isomorphic():
                p=gm.mapping
                break
        else:
            p={x:j for j,x in enumerate(sorted(H))}
            rep=nx.relabel_nodes(H,p)
            group=[tuple(f[i] for i in range(11)) for f in nx.isomorphism.GraphMatcher(rep,rep).isomorphisms_iter()]
            k=len(types);types.append((rep,group));lookup[sig].append(k)
        inside=tuple(sum(1<<j for j,y in enumerate(N) if G.has_edge(x,y)) for x in N)
        masks=tuple(sum(1<<p[y] for y in H if G.has_edge(x,y)) for x in N)
        wings.append((k,h.bit_count(),inside,masks))
@lru_cache(None)
def images(k,m):
    return tuple(sum(1<<p[j] for j in range(11) if m>>j&1) for p in types[k][1])
@lru_cache(None)
def symmetry(inside):
    return [p for p in permutations(range(6)) if all(
        ((inside[i]>>j)^(inside[p[i]]>>p[j]))&1==0 for i,j in C(range(6),2))]
data=[str(len(types))]
for T,_ in types:
    data.append(" ".join(str(sum(1<<v for v in T[i])) for i in range(11)))
data.append(str(len(wings)))
for k,e,D,m in wings:
    perms=symmetry(D)
    variants=sorted({min(tuple(t[j] for j in p) for p in perms) for t in zip(*(images(k,h) for h in m))})
    data.append(" ".join(map(str,(k,e,*D,*m,len(variants)))))
    data.extend(" ".join(map(str,t)) for t in variants)
print("11-common-red catalogue: rooted wings",len(wings),"distinct common-graph types",len(types),
      "elapsed",round(monotonic()-start,1),flush=True)

# Independently audit the projected minimal-blocker computation. At these
# budgets each overlay has very few free edges. Enumerate EVERY allowed
# cross mask, including nonminimal supersets; count whether it extends a
# minimal transversal and separately test the full red graph.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using Row=array<int,25>;
int wt(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
U low(U x){return x&-x;}
int pop(U x){return __builtin_popcountll(x);}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool clique(const Row& B,int S,int k){
    if(!k)return true;
    while(wt(S)>=k){int v=lo(S);S^=v;if(clique(B,S&B[ix(v)],k-1))return true;}
    return false;
}
struct Core{int B[11]{},alpha[2048]{},e=0;};
struct Wing{int k,e,D[6],m[6];vector<array<int,6>> variants;};
struct Count{long long al=0,budget=0,screens=0,masks=0,free=0,minimal=0,degree=0,six=0,critical=0,sparse=0;};
map<array<int,4>,Count> stats;
vector<U> crosses[5];
void choose(int i,int r,U m,int k){
    if(!r){crosses[k].push_back(m);return;}
    for(int j=i;j<=36-r;j++)choose(j+1,r-1,m|(U(1)<<j),k);
}
int emitted=0;
void run(const Core& t,const Wing& l,const Wing& r,const array<int,6>& h){
    int base=l.e+r.e-t.e,sl=0,sr=0;
    for(int i=0;i<6;i++){
        sl+=max(0,5-wt(l.D[i])-wt(l.m[i]));
        sr+=max(0,5-wt(r.D[i])-wt(h[i]));
    }
    Count* cnt[2];
    for(int e=89;e<=90;e++){
        auto& c=stats[{t.e,min(l.e,r.e),max(l.e,r.e),e}];cnt[e-89]=&c;
        c.al++;c.budget+=e>=base;c.screens+=e>=base+max(sl,sr);
    }
    if(base+max(sl,sr)>90)return;
    Row B{};
    for(int i=0;i<11;i++)B[i]=t.B[i];
    for(int i=0;i<6;i++){
        edge(B,11,12+i);edge(B,18,19+i);
        for(int j=0;j<i;j++){
            if(l.D[i]>>j&1)edge(B,12+i,12+j);
            if(r.D[i]>>j&1)edge(B,19+i,19+j);
        }
        for(int z=l.m[i];z;z^=lo(z))edge(B,12+i,ix(z));
        for(int z=h[i];z;z^=lo(z))edge(B,19+i,ix(z));
    }
    int el=0;for(int z:B)el+=wt(z);assert(el==2*base);
    int lm[64]{},rm[64]{},L[64]{1},R[64]{1};
    for(int q=1;q<64;q++){
        int i=ix(q),p=q^lo(q);
        lm[q]=lm[p]|l.m[i];rm[q]=rm[p]|h[i];
        L[q]=L[p]&&!(p&l.D[i]);R[q]=R[p]&&!(p&r.D[i]);
    }
    vector<U> cls;
    for(int a=1;a<64;a++)if(L[a])for(int b=1;b<64;b++)if(R[b]){
        int k=5-wt(a)-wt(b);
        if(k<0||t.alpha[2047&~(lm[a]|rm[b])]<k)continue;
        U rect=0;for(int q=a;q;q^=lo(q))rect|=U(b)<<(6*ix(q));
        cls.push_back(rect);
    }
    sort(cls.begin(),cls.end(),[](U a,U b){return pop(a)!=pop(b)?pop(a)<pop(b):a<b;});
    vector<U> prime;
    for(U q:cls){bool keep=true;for(U f:prime)if((f&q)==f){keep=false;break;}if(keep)prime.push_back(q);}
    for(int e=89;e<=90;e++){
        int k=e-base;if(k<max(sl,sr))continue;assert(k<=4);
        Count& c=*cnt[e-89];
        for(U x:crosses[k]){
            c.masks++;
            U privateBits=0;bool hit=true;
            for(U p:prime){
                U f=x&p;if(!f){hit=false;break;}if(!(f&(f-1)))privateBits|=f;
            }
            if(!hit)continue;
            c.free++;c.minimal+=privateBits==x;
            Row G=B,red{};
            for(U q=x;q;q^=low(q)){
                int i=__builtin_ctzll(q);edge(G,12+i/6,19+i%6);
            }
            int six=0;bool deg=true;
            for(int i=0;i<25;i++){
                red[i]=((1<<25)-1)^G[i]^(1<<i);
                int d=wt(G[i]);if(d<6)deg=false;if(d==6)six|=1<<i;
            }
            assert(!clique(red,(1<<25)-1,5));
            if(!deg)continue;c.degree++;
            for(int q=six;q;q^=lo(q))if(!(six&G[ix(q)]))deg=false;
            if(!deg)continue;c.six++;
            bool priv=true;
            for(int i=0;i<25&&priv;i++)for(int q=G[i]&((1<<i)-1);q;q^=lo(q))
                if(!clique(red,red[i]&red[ix(q)],3)){priv=false;break;}
            if(!priv)continue;c.critical++;
            if(clique(G,(1<<25)-1,6))continue;
            // Direct seven-set edge cap: at most 4*7-10=18.
            bool dense=false;
            for(int s=127;s<(1<<25);){
                int sum=0;for(int q=s;q;q^=lo(q))sum+=wt(G[ix(q)]&s);
                if(sum>36){dense=true;break;}
                int bit=lo(s),v=s+bit;s=v+(((v^s)/bit)>>2);
            }
            if(dense)continue;c.sparse++;
            if(emitted++<20){
                cout<<"G "<<e;for(int z:G)cout<<" "<<z;cout<<"\n";
            }
        }
    }
}
int main(){
    for(int i=0;i<=4;i++)choose(0,i,0,i);
    int n;cin>>n;vector<Core>T(n);
    for(auto& t:T){
        for(int& z:t.B){cin>>z;t.e+=wt(z);}t.e/=2;
        for(int q=1;q<2048;q++){
            int p=q^lo(q);t.alpha[q]=max(t.alpha[p],1+t.alpha[p&~t.B[ix(q)]]);
            assert(t.alpha[q]<=2);
        }
    }
    cin>>n;vector<Wing>W(n);
    for(auto& w:W){
        cin>>w.k>>w.e;for(int& z:w.D)cin>>z;for(int& z:w.m)cin>>z;
        int n;cin>>n;w.variants.resize(n);for(auto& t:w.variants)for(int& z:t)cin>>z;
    }
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(W[i].k==W[j].k){
        int x=i,y=j;if(W[x].variants.size()<W[y].variants.size())swap(x,y);
        for(auto& h:W[y].variants)run(T[W[x].k],W[x],W[y],h);
    }
    for(auto& [key,c]:stats){
        cout<<"S";for(int v:key)cout<<" "<<v;
        cout<<" "<<c.al<<" "<<c.budget<<" "<<c.screens<<" "<<c.masks<<" "<<c.free<<" "<<c.minimal
            <<" "<<c.degree<<" "<<c.six<<" "<<c.critical<<" "<<c.sparse<<"\n";
    }
}
'''
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"overlap")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    out=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=185).stdout
print("fields: all overlays, nonnegative cut budget, private-side degree bound, exact-size masks tested, "
      "red-K5-free, cut-minimal among those, all degrees>=6 among all K5-free, degree-six neighbour condition, "
      "global minimality, pass six/seven-set density")
totals=defaultdict(Counter)
for line in out.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="G":
        e,*B=z
        h=sum(1<<i for i,(v,w) in enumerate(C(range(25),2)) if B[v]>>w&1)
        print("unordered survivor",e,hex(h))
    else:
        t,a,b,e,*v=z
        totals[e,b==60].update(dict(enumerate(v)))
        if b==60:
            print((t,a,b,e),v)
print("totals by (budget, has 60-edge wing)",{k:[c[i] for i in range(10)] for k,c in totals.items()},
      "elapsed",round(monotonic()-start,2))
```
