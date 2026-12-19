```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
deadline = start + 267
lib = [int(x,16) for x in """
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
1ecf9042864843e604c0922023713e4488e10fd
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
assert Counter(h.bit_count() for h in lib)=={58:1,59:12,60:82}

def rows(n,edges):
    B=[0]*n
    for i,j in edges:
        B[i]|=1<<j
        B[j]|=1<<i
    return B

def audit(B,o):
    red=sum(all(not(B[i]>>j&1) for i,j in C(Q,2)) for Q in C(o,5))
    blue=sum(bool((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1)
             for a,b,c,d,e,f in C(o,6))
    return red,blue

# Recheck the side of the Ramsey fork that is supported by an object.
T12=list(C(range(12),2))
h=0x55295ebbc1a0570
B24=rows(24,[(a+d,b+d) for j,(a,b) in enumerate(T12) if not(h>>j&1) for d in (0,12)])
assert audit(B24,range(24))==(0,0)
print("24-vertex red join: red K5 / ordered blue AP6 = 0/42504, 0/134596",flush=True)

# Degree-six blue twins, now with every 60-edge member of the catalogue.
# A common-red 12-set of any red pair is an ordered K3/AP6 avoider.
# Test also its extension by each outside vertex, without accidentally
# requiring that vertex to preserve red-triangle-freeness.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,25>;using U=uint64_t;
const int A=(1<<18)-1,ALL=(1<<25)-1;
int wt(int h){return __builtin_popcount((unsigned)h);}
int lo(int h){return h&-h;}
int ix(int h){return __builtin_ctz((unsigned)h);}
void edge(Row& B,int u,int v){B[u]|=1<<v;B[v]|=1<<u;}
bool clique(const Row& B,int h,int k){
    if(!k)return true;
    while(wt(h)>=k){int b=lo(h);h^=b;if(clique(B,h&B[ix(b)],k-1))return true;}return false;
}
U mix(U k){k^=k>>30;k*=0xbf58476d1ce4e5b9ULL;k^=k>>27;k*=0x94d049bb133111ebULL;return k^(k>>31);}
U sig(const Row& B,int S,int marked=0){
    U a[25],col[25];int n=0;
    for(int q=S;q;q^=lo(q)){
        int v=ix(q);col[v]=mix(1+2*wt(B[v]&S)+bool(marked&lo(q)));
    }
    for(int q=S;q;q^=lo(q)){
        int v=ix(q);U h=0;
        for(int p=B[v]&S;p;p^=lo(p))h+=col[ix(p)];
        a[n++]=mix(h)^col[v];
    }
    sort(a,a+n);U h=n;for(int i=0;i<n;i++)h=h*0x9e3779b185ebca87ULL+a[i];return h;
}
Row sm{};unordered_set<U> cat[19],one;int cnt[13]{};
void extensions(){
    bool bad[13][4096]{};int pat[][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
    for(int s=0;s<4096;s++)if(wt(s)==5){
        int v[5],n=0;for(int q=s;q;q^=lo(q))v[n++]=ix(q);
        for(int j=0;j<=5;j++){
            int t[6],req=0;bool ok=true;for(int i=0;i<6;i++)t[i]=i==j?-1:v[i-(i>j)];
            for(auto& p:pat){
                int a=t[p[0]],b=t[p[1]];
                if(min(a,b)<0)req|=1<<max(a,b);
                else if(!(sm[a]&(1<<b))){ok=false;break;}
            }
            if(ok)for(int g=j?v[j-1]+1:0;g<=(j==5?12:v[j]);g++)bad[g][req]=true;
        }
    }
    bool any[4096]{};
    for(auto& z:bad){
        for(int b=1;b<4096;b*=2)for(int q=0;q<4096;q++)if(q&b)z[q]|=z[q^b];
        for(int q=0;q<4096;q++)any[q]|=!z[q];
    }
    for(int q=0;q<4096;q++)if(any[q])one.insert(sig(sm,4095,q));
}
void dfs0(int,int,int);
void ext(int n,int d,int f,int red,int rem){
    int S=((1<<n)-1)^red;
    if(!((S&(S-1))&f)){
        sm[n]=S;for(int q=S;q;q^=lo(q))sm[ix(q)]|=1<<n;
        int x=S&d,h=f|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0);
        dfs0(n+1,d|S,h);
        for(int q=S;q;q^=lo(q))sm[ix(q)]^=1<<n;sm[n]=0;
    }
    while(rem){int b=lo(rem);rem^=b;ext(n,d,f,red|b,rem&sm[ix(b)]);}
}
void dfs0(int n,int d,int f){
    cnt[n]++;if(n>=10)cat[n].insert(sig(sm,(1<<n)-1));
    if(n==12)extensions();else ext(n,d,f,0,(1<<n)-1);
}
bool dense(const Row& R,int rem,int sel,int k,int missing){
    if(!k)return true;
    while(wt(rem)>=k){
        int b=lo(rem);rem^=b;int c=wt(R[ix(b)]&sel);
        if(c<=missing&&dense(R,rem,sel|b,k-1,missing-c))return true;
    }
    return false;
}
struct Core{
    Row B{};int e,def=0;vector<int> tran[4],dom[9];vector<unsigned char> dist[4];
    void init(){
        const int n=A+1;vector<unsigned char> alp(n);vector<int> ne(n),slack(n);
        vector<unsigned char> valid(n,1);
        for(int i=0;i<18;i++)if(wt(B[i])==5){
            def|=1<<i;int t=A^B[i]^(1<<i);assert(wt(t)==12);
            vector<unsigned char> table(n);
            for(int q=t;;q=(q-1)&t){table[q]=one.count(sig(B,t,q));if(!q)break;}
            for(int q=0;q<n;q++)valid[q]&=table[q&t];
        }
        assert(def);
        for(int s=0;s<n;s++){
            if(s){int v=ix(s),p=s^lo(s);alp[s]=max(int(alp[p]),1+alp[p&~B[v]]);ne[s]=ne[p]+wt(p&B[v]);}
            int j=1+wt(s);slack[s]=(j<5?j*(j-1)/2:4*j-10)-ne[s]-wt(s);
        }
        for(int b=1;b<n;b*=2)for(int s=0;s<n;s++)if(s&b)slack[s]=min(slack[s],slack[s^b]);
        for(int b=1;b<n;b*=2)for(int s=0;s<n;s++)if(!(s&b))slack[s]=min(slack[s],1+slack[s|b]);
        for(int s=0;s<n;s++)if(valid[s]&&wt(s)<=66-e&&slack[s]>=0&&!clique(B,s,5))dom[wt(s)].push_back(s);
        for(int r=1;r<=3;r++){
            auto& d=dist[r];d.resize(n);
            for(int s=A;s>=0;s--){
                if(alp[A^s]<r){
                    bool minimal=true;
                    for(int q=s;q;q^=lo(q))if(alp[(A^s)|lo(q)]<r){minimal=false;break;}
                    if(minimal)tran[r].push_back(s);
                }else{
                    int z=20;for(int q=A^s;q;q^=lo(q))z=min(z,1+d[s|lo(q)]);d[s]=z;
                }
            }
        }
    }
};
struct Rule{int S,r;};
struct Job{
    const Core& c;int b,e,k[5],D[5]{},mask[5]{},pre[5]{};
    vector<Rule> Q;vector<int> dom[5];long long ct[6]{};
    Job(const Core& c,int b,int e):c(c),b(b),e(e){}
    void init(){
        int h=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,h++)if(b>>h&1){D[i]|=1<<j;D[j]|=1<<i;}
        for(int s=1;s<32;s++)if(wt(s)>=2&&wt(s)<=4){
            bool ok=true;for(int q=s;q;q^=lo(q))if(D[ix(q)]&s)ok=false;
            if(ok)Q.push_back({s,5-wt(s)});
        }
        for(int i=0;i<5;i++){
            for(int j=0;j<i;j++)if(k[j]==k[i]&&!((D[j]^D[i])&~((1<<i)|(1<<j))))pre[i]|=1<<j;
            for(int m:c.dom[k[i]]){
                bool ok=true;
                for(auto R:Q)if(R.S&(1<<i)){
                    int a=0;for(int q=R.S^(1<<i);q;q^=lo(q))a+=k[ix(q)];
                    if(c.dist[R.r][m]>a){ok=false;break;}
                }
                if(ok)dom[i].push_back(m);
            }
        }
    }
    void leaf(){
        ct[1]++;
        for(int i=0;i<5;i++)for(int p=mask[i];p;p^=lo(p)){
            bool priv=false;for(auto R:Q)if(R.S&(1<<i)){
                int z=mask[i]^lo(p);
                for(int q=R.S^(1<<i);q;q^=lo(q))z|=mask[ix(q)];
                if(c.dist[R.r][z]){priv=true;break;}
            }
            if(!priv)return;
        }
        ct[2]++;
        Row B=c.B,R{};edge(B,23,24);
        for(int i=0;i<5;i++){
            edge(B,18+i,23);edge(B,18+i,24);
            for(int j=0;j<i;j++)if(D[i]>>j&1)edge(B,18+i,18+j);
            for(int q=mask[i];q;q^=lo(q))edge(B,18+i,ix(q));
        }
        int six=0,ds=0;
        for(int i=0;i<25;i++){
            int d=wt(B[i]);if(d<6)return;ds+=d;if(d==6)six|=1<<i;
            R[i]=ALL^B[i]^(1<<i);
        }
        assert(ds==2*e&&!clique(R,ALL,5));
        if(clique(R,six,4)||clique(B,ALL,6))return;
        for(int i=0;i<25;i++)if(wt(B[i])==7&&clique(R,R[i]&six,3))return;
        for(int q=six;q;q^=lo(q)){
            int v=ix(q);if(!(B[v]&six))return;
            int s=R[v],sum=0,mn=18;
            for(int p=s;p;p^=lo(p)){int d=wt(B[ix(p)]&s);mn=min(mn,d);sum+=d;}
            if(mn<5||sum<116||sum>2*(e-29))return;
            if(mn==5&&sum<=120&&!cat[18].count(sig(B,s)))return;
        }
        for(int i=0;i<25;i++)for(int p=B[i]&((1<<i)-1);p;p^=lo(p))
            if(!clique(R,R[i]&R[ix(p)],3))return;
        ct[3]++;
        for(int i=0;i<25;i++)for(int p=R[i]&((1<<i)-1);p;p^=lo(p)){
            int s=R[i]&R[ix(p)],n=wt(s);
            if(n>12||(n>=10&&!cat[n].count(sig(B,s))))return;
            if(n==12)for(int q=ALL^s;q;q^=lo(q))
                if(!one.count(sig(B,s,B[ix(q)]&s)))return;
        }
        ct[4]++;
        for(int n=7;n<=10;n++)if(dense(R,ALL,0,n,n*(n-1)/2-4*n+9))return;
        ct[5]++;
        cout<<"G "<<e;for(int h:B)cout<<" "<<h;cout<<"\n";
    }
    void dfs(int assigned,int U){
        ct[0]++;if(assigned==31){if(!(c.def&~U))leaf();return;}
        int rem=31^assigned,need[32]{},un[32]{},best=-1,score=-1000000;
        for(auto R:Q){
            for(int q=R.S;q;q^=lo(q)){
                int i=ix(q);if(assigned&lo(q))un[R.S]|=mask[i];else need[R.S]+=k[i];
            }
            if(c.dist[R.r][un[R.S]]>need[R.S])return;
        }
        for(int q=rem;q;q^=lo(q)){
            int i=ix(q);if(pre[i]&rem)continue;int z=-12*k[i];
            for(auto R:Q)if(R.S&lo(q))z+=max(0,6-need[R.S]+c.dist[R.r][un[R.S]])*(1+wt(R.S&assigned));
            if(z>score){best=i;score=z;}
        }
        assert(best>=0);
        int lb=0;for(int q=pre[best];q;q^=lo(q))lb=max(lb,mask[ix(q)]);
        const vector<int>* L=&dom[best];vector<int> small;
        for(auto R:Q)if((R.S&rem)==(1<<best)&&need[R.S]==c.dist[R.r][un[R.S]]){
            for(int t:c.tran[R.r]){int z=t&~un[R.S];if(wt(z)==k[best])small.push_back(z);}
            sort(small.begin(),small.end());small.erase(unique(small.begin(),small.end()),small.end());
            L=&small;break;
        }
        for(int m:*L){
            if(m<lb||(L==&small&&!binary_search(dom[best].begin(),dom[best].end(),m)))continue;
            bool ok=true;for(auto R:Q)if((R.S&(1<<best))&&c.dist[R.r][un[R.S]|m]>need[R.S]-k[best]){ok=false;break;}
            if(ok){mask[best]=m;dfs(assigned|(1<<best),U|m);}
        }
    }
};
int main(){
    dfs0(0,0,0);assert(cnt[11]==288512&&cnt[12]==301);
    cout<<"C "<<cat[10].size()<<" "<<cat[11].size()<<" "<<cat[12].size()<<" "<<one.size()<<"\n";
    int n;cin>>n;vector<Row> base(n);vector<int> m(n);
    for(int i=0;i<n;i++){cin>>m[i];for(int j=0;j<18;j++)cin>>base[i][j];cat[18].insert(sig(base[i],A));}
    int nj;cin>>nj;vector<array<int,7>> jobs(nj);for(auto& t:jobs)for(int& x:t)cin>>x;
    for(int i=0;i<n;i++)if(m[i]==60){
        Core c;c.B=base[i];c.e=m[i];c.init();
        long long a[2][6]{};
        for(auto t:jobs){
            Job x(c,t[0],t[1]);for(int j=0;j<5;j++)x.k[j]=t[j+2];x.init();
            if(all_of(begin(x.dom),end(x.dom),[](const auto& z){return !z.empty();}))x.dfs(0,0);
            for(int j=0;j<6;j++)a[t[1]-89][j]+=x.ct[j];
        }
        for(int k=0;k<2;k++){cout<<"S "<<i<<" "<<89+k;for(auto x:a[k])cout<<" "<<x;cout<<"\n";}
    }
}
'''
E5=list(C(range(5),2))
jobs=[]
for G in nx.graph_atlas_g():
    if len(G)!=5 or not 1<=G.number_of_edges()<=7 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    E={tuple(sorted(p)) for p in G.edges()}
    b=sum(1<<i for i,p in enumerate(E5) if p in E)
    aut=[p for p in permutations(range(5)) if all(((i,j) in E)==(tuple(sorted((p[i],p[j]))) in E) for i,j in E5)]
    rules=[(Q,5-r) for r in (2,3,4) for Q in C(range(5),r) if not E.intersection(C(Q,2))]
    lo=[max(0,4-G.degree(i)) for i in range(5)]
    def gen(w,remaining):
        i=len(w)
        if i==5:
            if not remaining and all(sum(w[v] for v in q)>=(0,18,13,6)[r] for q,r in rules):
                if all(w<=tuple(w[v] for v in p) for p in aut):
                    yield w
            return
        for k in range(max(lo[i],remaining-(4-i)*6),min(6,remaining-sum(lo[i+1:]))+1):
            yield from gen(w+(k,),remaining-k)
    for e in (89,90):
        jobs.extend((b,e,*w) for w in gen((),e-71-len(E)))
data=[str(len(lib))]
for h in lib:
    B=rows(18,[p for j,p in enumerate(C(range(18),2)) if h>>j&1])
    data.append(" ".join(map(str,(h.bit_count(),*B))))
data.append(str(len(jobs)))
data.extend(" ".join(map(str,z)) for z in jobs)
print("new twin projection: 82 wings, degree-shape jobs per wing",Counter(z[1] for z in jobs),flush=True)
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"candidate")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    res=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=155)

P25=list(C(range(25),2))
counts=defaultdict(Counter)
iso=defaultdict(list)
examples=Counter()
for line in res.stdout.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="C":
        print("necessary fingerprints: common-red 10/11/12 and marked T+one",z,flush=True)
    elif tag=="S":
        g,e,*v=z
        counts[e].update(dict(enumerate(v)))
    else:
        e,*B=z
        E=frozenset((i,j) for i,j in P25 if B[i]>>j&1)
        G=nx.Graph()
        G.add_nodes_from(range(25));G.add_edges_from(E)
        key=tuple(sorted((len(G[v]),tuple(sorted(len(G[u]) for u in G[v]))) for v in G))
        for H,Hedges in iso[key]:
            if nx.is_isomorphic(G,H):
                E=Hedges
                break
        else:
            iso[key].append((G,E))
        examples[E]+=1
print("nodes/cuts/cut-minimal/degree+globally-private/common-red+one/density",
      {e:[c[i] for i in range(6)] for e,c in counts.items()},
      "unmarked survivors by budget",dict(Counter(map(len,examples))),"sec",round(monotonic()-start,1),flush=True)

def bounded(g,ass,t):
    t=min(t,deadline-monotonic())
    if t<=0:
        return None
    clock=Timer(t,g.interrupt)
    clock.daemon=True
    clock.start()
    try:
        return g.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        clock.cancel();clock.join();g.clear_interrupt()

def tournament(n):
    T={p:i+1 for i,p in enumerate(C(range(n),2))}
    def lt(i,j):
        return T[i,j] if i<j else -T[j,i]
    F=[]
    for i,j,k in C(range(n),3):
        F.extend(([-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]))
    return T,lt,F

def replay(E):
    V=sorted(set(v for p in E for v in p))
    n=len(V);T,lt,F=tournament(n)
    B=[set() for _ in V]
    for v,w in E:
        i,j=V.index(v),V.index(w);B[i].add(j);B[j].add(i)
    def walk(q):
        if len(q)==6:
            a,f,b,e,c,d=q
            F.append([-lt(i,j) for i,j in zip((a,b,c,d,e),(b,c,d,e,f))])
            return
        for v in B[q[-1]].difference(q):
            walk(q+(v,))
    for i in range(n):
        walk((i,))
    with Solver(name="g3",bootstrap_with=F,with_proof=True) as g:
        if bounded(g,[],6) is not False:
            return 0
        pr=g.get_proof() or []
    nstep=0
    with Solver(name="m22",bootstrap_with=F) as s:
        for line in pr+["0"]:
            if line.startswith("d"):
                continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            ok,_=s.propagate(assumptions=[-x for x in c])
            assert not ok
            s.add_clause(c)
            nstep+=1
            if not c:
                return nstep
    raise AssertionError("no contradiction")

def order(E):
    T,lt,F=tournament(25);top=len(T);D={};sel={}
    B=[set() for _ in range(25)]
    for i,j in sorted(E):
        B[i].add(j);B[j].add(i)
        top+=1;sel[i,j]=top
        for a,b in ((i,j),(j,i)):
            for k in range(1,5):
                top+=1;D[a,b,k]=top
            u=D[a,b,1]
            F.extend(([-sel[i,j],-lt(a,b),u],[-u,sel[i,j]],[-u,lt(a,b)]))
    for j in range(25):
        for i in B[j]:
            u=D[i,j,1]
            for a in B[j]-{i}:
                for k in (2,4):
                    F.append([-D[a,j,k-1],-lt(a,i),-u,D[i,j,k]])
            for f in B[i]-{j}:
                F.extend(([-D[i,f,2],-lt(j,f),-u,D[i,j,3]],[-D[i,f,4],-lt(j,f),-u]))
    rev={v:p for p,v in sel.items()}
    with Solver(name="g4",bootstrap_with=F) as g:
        ans=bounded(g,list(rev),5)
        if ans is None:
            return "unknown",None,0
        if ans:
            positive=set(v for v in g.get_model() if v>0)
            o=sorted(range(25),key=lambda j:sum((T[i,j] in positive if i<j else T[j,i] not in positive)
                                                for i in range(25) if i!=j))
            nr,na=audit(rows(25,E),o)
            assert nr==na==0
            mask=sum(1<<t for t,(i,j) in enumerate(P25) if o[j] not in B[o[i]])
            print("WITNESS red mask",hex(mask),"blue edges",len(E),"redK5/AP6",nr,na,flush=True)
            return "ordered",None,0
        K={rev[v] for v in g.get_core()}
        for v in sorted(range(25),key=lambda v:sum(v in p for p in K)):
            H=[sel[p] for p in K if v not in p]
            if len(H)<len(K) and bounded(g,H,.1) is False:
                K={rev[x] for x in g.get_core()}
    n=replay(K)
    return ("replayed" if n else "unreplayed"),frozenset(K),n

cached=[]
status=Counter()
pending=[]
steps=0
for E,mult in sorted(examples.items(),key=lambda z:(len(z[0]),-z[1])):
    if any(K<=E for K in cached):
        status[len(E),"contains replayed obstruction"]+=1
        continue
    if monotonic()>deadline-2:
        ans,K,n="unprocessed",None,0
    else:
        ans,K,n=order(E)
    steps+=n;status[len(E),ans]+=1
    if ans=="replayed":
        cached.append(K)
    elif ans=="ordered":
        break
    else:
        pending.append((len(E),hex(sum(1<<k for k,p in enumerate(P25) if p in E))))
print("60-edge wing twin cases: unrestricted order outcomes",dict(status),
      "RUP additions",steps,"unresolved count",len(pending),"first unresolved BLUE masks",pending[:5],
      "elapsed",round(monotonic()-start,2))
```
