```python
# Height 6, unique marked line B of height 5 or 6. Allow ALL 27 other
# lines to have height 0 or 1 independently; do not impose a skew-pair filter.
# Project out the binary lines by a rigorous upper bound on volume.
import itertools, math, pathlib, subprocess, tempfile
from collections import Counter

pt = [1 << i for i in range(8)]
L = [sum(t) for t in itertools.combinations(pt, 2)]
pairs = [pt[i] | pt[i+4] for i in range(4)]
X = pairs[0] | pairs[2]
Q = [s | t for s,t in itertools.combinations(pairs,2) if s | t != X]
sub = lambda s,t: s&t == s
H = sorted(Q + [sum(t) for t in itertools.combinations(pt,3)
                if not any(sub(sum(t),q) for q in Q)])
aut = []
for pi in itertools.permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}: continue
    for f in itertools.product(range(2),repeat=4):
        img = [1 << (pi[i%4]+4*(i//4 ^ f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Bs = sorted({min(g[l] for g in aut) for l in L})
name = lambda s: ''.join(str(i+1) for i in range(8) if s>>i&1)

# A binary line contributes zero to P and at most k_L-1 to V since delta>=0.
# Each off-pencil plane of height <=2 pays one unit of its cube per incident
# positive binary line: at height 1 there is at most one (two meeting lines
# violate [p,H], two disjoint lines violate [empty,H]); at height 2, 8>=6.
# Thus its uncharged line bonus is at most max(0,n_high(L)-1), where "high"
# comprises the marked pencil and retained off-pencil planes of height >=3.
# Adding a high plane increases this upper bound by <=6 and costs >=27.
# Consequently it suffices to keep the descending prefix FIRST making P<0.
def profiles(V,P):
    ans = []
    def visit(t,left,score,seq):
        if score<=0:
            ans.append(tuple(seq))
            return
        if t<3: return
        # Exact optimistic cost, allowing six units of line bonus per plane.
        if (t**3-6)*score > left*math.comb(t,3): return
        if left>=t**3-6:
            visit(t,left-(t**3-6),score-math.comb(t,3),seq+[t])
        visit(t-1,left,score,seq)
    visit(6,V-1,P+1,[])
    return ans

jobs = []
for u in (5,6):
    for B in Bs:
        pencil = [h for h in H if sub(B,h)]
        stab = [g for g in aut if g[B]==B]
        for mask in range(1<<len(pencil)) if u==5 else [0]:
            high = {h for j,h in enumerate(pencil) if mask>>j&1}
            if tuple(sorted(high)) != min(tuple(sorted(g[h] for h in high)) for g in stab):
                continue
            fixed = {h:6 if h in high else u for h in pencil}
            k=len(pencil)
            d=12+(k-1)*u-sum(fixed.values())
            assert d>=0
            V=1728-sum(t**3 for t in fixed.values())+(k-1)*u**3-3*d*u*u
            P=165-sum(math.comb(t,3) for t in fixed.values())+(1-d)*math.comb(u,2)+(k-1)*math.comb(u,3)
            seqs=profiles(V,P)
            gr=[g for g in stab if {g[h] for h in high}==high]
            jobs.append((B,u,mask,V,P,fixed,[min(g[h] for g in gr) for h in H],seqs))
print("pencil orbit counts (all, with admissible sign prefixes):",
      {u:(sum(j[1]==u for j in jobs),sum(j[1]==u and bool(j[-1]) for j in jobs)) for u in (5,6)},
      "prefix counts by (u,number of pencil increases):",
      sorted({(u,m.bit_count(),len(s)) for _,u,m,_,_,_,_,s in jobs}),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
struct Edge{int mask,h;};
int H[41],L[28],B,u,orb[41],ht[41],base[41],cap[28],used[28],budget[28],cnt[28];
int idx[8][41],maskid,vol0,score0;
unsigned long long keyp[8];
vector<int> lines[41],off;
unordered_map<unsigned long long,bool> memo[8];
unsigned long long nodes,cutline,cutpoint,cutempty,cutvol,surv;
bool expired;
auto deadline_=chrono::steady_clock::now(), global_=deadline_;
struct Node {array<int,7> child{}; bool end=false; int mincost=100000;};
vector<Node> trie;

// A floating tableau only proposes a packing. Every rejection below uses
// val > budget * max_element_load with NONNEGATIVE INTEGER charges.
bool reject(const vector<Edge>& v,int cash){
    int m=v.size(),n=m+8,bas[8];
    if(!m)return false;
    double a[9][62]={};
    for(int e=0;e<8;++e) {
        for(int i=0;i<m;++i)a[e][i]=(v[i].mask>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].h;
    for(int step=0;step<110;++step) {
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double q=a[e][n]/a[e][j];
            if(r<0||q<a[r][n]/a[r][j]-1e-8||
               (fabs(q-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
        }
        if(r<0)return false;
        double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
        for(int e=0;e<9;++e)if(e!=r){
            double f=a[e][j];if(fabs(f)<1e-13)continue;
            for(int t=0;t<=n;++t)a[e][t]-=f*a[r][t];
        }
        bas[r]=j;
    }
    if(a[8][n]<cash+1e-8)return false;
    long long val=0,load[8]={};
    for(int e=0;e<8;++e)if(bas[e]<m){
        auto edge=v[bas[e]];
        long long z=max(0LL,llround(100000*a[e][n]));
        val+=z*edge.h;
        for(int k=0;k<8;++k)if(edge.mask>>k&1)load[k]+=z;
    }
    return val>cash*(*max_element(load,load+8));
}
bool point(int e){
    auto &c=memo[e];auto it=c.find(keyp[e]);if(it!=c.end())return it->second;
    vector<Edge> v;int p=1<<e;
    for(int j=0;j<41;++j)if(ht[j]&&(H[j]&p)){
        int partner=B&~p;
        int debit=(B&p)&&(H[j]&partner)?u:0;
        if(ht[j]>debit)v.push_back({H[j]&~p,ht[j]-debit});
    }
    bool bad=reject(v,12-((p&B)?u:0));
    c[keyp[e]]=bad;return bad;
}
bool emptybad(){
    vector<Edge> v={{B,u}};
    for(int j=0;j<41;++j)if(ht[j]&&(!base[j]||ht[j]>u))v.push_back({H[j],ht[j]});
    return reject(v,12);
}
int price(int at){
    if(trie[at].end)return trie[at].mincost=0;
    for(int t=3;t<=6;++t)if(int nxt=trie[at].child[t])
        trie[at].mincost=min(trie[at].mincost,t*t*t-6+price(nxt));
    return trie[at].mincost;
}
void dfs(int at,int prev,int from,int V){
    ++nodes;
    if((nodes&1023)==0&&chrono::steady_clock::now()>deadline_){expired=true;return;}
    if(V<=trie[at].mincost){++cutvol;return;}
    if(trie[at].end){
        ++surv;
        if(surv==1){
            printf("RELAXATION SURVIVOR Bmask=%d u=%d pencilmask=%d prefixVupper=%d mask:height",B,u,maskid,V);
            for(int j=0;j<41;++j)if(ht[j])printf(" %d:%d",H[j],ht[j]);
            puts("");fflush(stdout);
        }
        return;
    }
    for(int t=6;t>=3;--t){
        int nxt=trie[at].child[t];if(!nxt)continue;
        for(int ix=(t==prev?from:0);ix<(int)off.size();++ix){
            if(expired||surv)return;
            int j=off[ix];if(ht[j]||(!at&&orb[j]!=H[j]))continue;
            int V1=V-t*t*t;bool bad=false;
            for(int l:lines[j]){
                if(used[l]+t-cap[l]>budget[l]){bad=true;break;}
                if(cap[l]&&cnt[l])++V1;
            }
            if(bad){++cutline;continue;}
            if(V1<=trie[nxt].mincost){++cutvol;continue;}
            ht[j]=t;
            for(int l:lines[j]){used[l]+=t-cap[l];++cnt[l];}
            for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]|=(unsigned long long)t<<(3*idx[e][j]);
            for(int e=0;e<8;++e)if((H[j]>>e&1)&&point(e)){bad=true;++cutpoint;break;}
            if(!bad&&emptybad()){bad=true;++cutempty;}
            if(!bad)dfs(nxt,t,ix+1,V1);
            for(int e=0;e<8;++e)if(H[j]>>e&1)keyp[e]^=(unsigned long long)t<<(3*idx[e][j]);
            for(int l:lines[j]){used[l]-=t-cap[l];--cnt[l];}
            ht[j]=0;
        }
    }
}
int main(){
    global_=chrono::steady_clock::now()+chrono::seconds(250);
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j)for(int l=0;l<28;++l)if((H[j]&L[l])==L[l])lines[j].push_back(l);
    int maps=0,closed=0,timed=0,alive=0;map<pair<int,int>,array<int,3>> tab;
    while(scanf("%d%d%d%d%d",&B,&u,&maskid,&vol0,&score0)==5){
        for(int &h:base)if(scanf("%d",&h)!=1)return 2;
        for(int &o:orb)if(scanf("%d",&o)!=1)return 2;
        int n;if(scanf("%d",&n)!=1)return 2;
        trie.clear();trie.emplace_back();
        for(int a=0;a<n;++a){
            int k,at=0;if(scanf("%d",&k)!=1)return 2;
            while(k--){int t;if(scanf("%d",&t)!=1)return 2;
                if(!trie[at].child[t]){trie[at].child[t]=trie.size();trie.emplace_back();}
                at=trie[at].child[t];
            }
            trie[at].end=true;
        }
        auto &out=tab[{B,u}];++maps;
        if(!n){++closed;++out[0];continue;}
        if(chrono::steady_clock::now()>=global_){++timed;++out[1];continue;}
        price(0);off.clear();
        copy(base,base+41,ht);
        for(int j=0;j<41;++j)if(!ht[j])off.push_back(j);
        for(int l=0;l<28;++l){
            cap[l]=1;cnt[l]=used[l]=0;
            for(int j=0;j<41;++j)if(base[j]&&(H[j]&L[l])==L[l]){
                ++cnt[l];if(base[j]==u)cap[l]=0;
            }
            // For b_l<=cap, sum_H (c_H-cap)_+ <= 12-cap:
            // sum_H(c_H-b_l)<=12-b_l; if any summand exceeds cap-b_l,
            // truncation saves at least cap-b_l. No off plane contains B.
            budget[l]=12-cap[l];
            for(int j=0;j<41;++j)if(base[j]&&(H[j]&L[l])==L[l])used[l]+=base[j]-cap[l];
        }
        for(int e=0;e<8;++e){int k=0;memo[e].clear();keyp[e]=0;
            for(int j:off)if(H[j]>>e&1)idx[e][j]=k++;
            if(k>21)return 2;
        }
        deadline_=min(global_,chrono::steady_clock::now()+chrono::seconds(16));
        nodes=cutline=cutpoint=cutempty=cutvol=surv=0;expired=false;
        dfs(0,0,0,vol0);
        if(expired){++timed;++out[1];}else if(surv){++alive;++out[2];}else{++closed;++out[0];}
        printf("Bmask=%d u=%d pencilmask=%d prefixes=%d nodes=%llu prunes(line,point,empty,V)=%llu,%llu,%llu,%llu %s\n",
               B,u,maskid,n,nodes,cutline,cutpoint,cutempty,cutvol,
               expired?"OPEN-time":surv?"OPEN-survivor":"EXACTLY EXCLUDED");
        fflush(stdout);
    }
    for(auto x:tab)printf("SUMMARY Bmask=%d u=%d excluded=%d timeout_or_unrun=%d relaxed_survivor=%d\n",
        x.first.first,x.first.second,x.second[0],x.second[1],x.second[2]);
    printf("pencil patterns %d: exact exclusions %d, time %d, relaxation survivors %d\n",maps,closed,timed,alive);
}
'''
data=[*H,*L]
for B,u,m,V,P,fixed,orbs,seqs in sorted(jobs,key=lambda j:(len(j[-1]),j[1],j[0],j[2])):
    data.extend([B,u,m,V,P,*(fixed.get(h,0) for h in H),*orbs,len(seqs)])
    for seq in seqs:data.extend([len(seq),*seq])
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"search.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"search.cpp"),"-o",str(p/"search")],check=True)
    subprocess.run([str(p/"search")],input=" ".join(map(str,data)),text=True,timeout=264,check=True)
```
