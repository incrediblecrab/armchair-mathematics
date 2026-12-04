```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Enumerate complete 30-letter rank words, not just independently viable
# prefix partitions.  Each binary projection must be one of the checked
# two-rank words at the SAME linear cut. Then test the full mandatory-blue
# graph. This computation does not assign the edge between the anchors.
W = defaultdict(set)
for low in combinations(range(10),5):
    w = tuple(int(i not in low) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)):
        continue
    for cut in range(11):
        seq = list(range(cut,10))+list(range(cut))
        def blue(x,y):
            i,j = sorted((x,y))
            return w[i]>=w[j]
        if not any(blue(a,f) and blue(f,b) and blue(b,e) and blue(e,c) and blue(c,d)
                   for a,b,c,d,e,f in combinations(seq,6)):
            h = w[:cut].count(0)
            W[h,cut-h].add(w)

Hs = []
for t in combinations_with_replacement(range(6),6):
    H = tuple(reversed(t))
    if all((H[r],H[s]) in W for r,s in combinations(range(6),2)):
        Hs.append(H)
print("rank-only candidate cuts:",Counter(map(sum,Hs)),
      "binary words per cut:",{str(k):len(v) for k,v in sorted(W.items())},flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U = uint64_t;
using Clock = chrono::steady_clock;
using Mat = array<U,38>;
const U ONE=1;
int H[6],m,word[30],cnt[6],code[6][6];
bool allowed[6][6][2048];
unsigned long long leaves,valid,nodes,onechecks,starchecks;
bool stopped;
Clock::time_point deadline;

bool ap(const Mat &b,int n){
    Mat p=b,q{};
    U seen=0;
    for(int i=0;i<n;++i){q[i]=b[i]&seen; seen|=p[i];}
    for(int i=0;i<n;++i)p[i]=q[i] ? b[i]&((ONE<<(63-__builtin_clzll(q[i])))-1):0;
    seen=0;
    for(int i=0;i<n;++i){q[i]=b[i]&seen; seen|=p[i];}
    for(int i=0;i<n;++i)if(q[i] && (b[i]&((ONE<<(63-__builtin_clzll(q[i])))-1)))return true;
    return false;
}
void edge(Mat &b,int u,int v){
    if(u>v)swap(u,v);
    b[u]|=ONE<<v;
}
bool rankblue(int i,int j){return word[min(i,j)]>=word[max(i,j)];}
struct Star{
    U mask;
    array<int,30> rv;
    Mat blue;
    int a;
};
vector<Star> stars;
array<set<U>,38> keep;
// Rather than losing a word on timeout, mark the whole cut unresolved.
array<set<U>,38> pending;
array<int,38> raw{};
array<set<U>,38> allraw;

void checkword(){
    ++leaves;
    Mat b{};
    for(int i=0;i<30;++i)
        for(int j=i+1;j<30;++j)
            if(rankblue(i,j))edge(b,(i+30-m)%30,(j+30-m)%30);
    if(ap(b,30))return;
    ++valid;
    // Every outsider belongs to one of these two gap ranges. These wide
    // ranges are not assumed as a lemma: independently test ALL gaps in
    // both orientations using this entire word before using the filter.
    bool ok[2][31][2]{};
    for(int pre=0;pre<2;++pre)for(int gap=0;gap<=30;++gap){
        if(pre ? gap>m : gap<m)continue;
        int idx[30];
        int cut=1+m+pre;
        for(int i=0;i<30;++i)idx[i]=(1+i+(i>=gap)+32-cut)%32;
        int a=(32-cut)%32,x=(1+gap+32-cut)%32;
        for(int early=0;early<2;++early){
            Mat z{};
            edge(z,a,x);
            for(int i=0;i<30;++i){
                if((i<gap)==bool(early))edge(z,idx[i],x);
                for(int j=i+1;j<30;++j)
                    if(rankblue(i,j))edge(z,idx[i],idx[j]);
            }
            ok[pre][gap][early]=!ap(z,32);
            ++onechecks;
        }
    }
    for(auto &s:stars){
        if(keep[s.a].count(s.mask))continue;
        int red=0;
        bool possible=true;
        for(int t=0;t<37;++t){
            if(!(s.mask>>t&1)){++red;continue;}
            int pre=t<37-s.a;
            int side=t<15;
            if(!ok[pre][red][side]){possible=false;break;}
        }
        if(!possible)continue;
        Mat z=s.blue;
        for(int i=0;i<30;++i)for(int j=i+1;j<30;++j)
            if(rankblue(i,j))edge(z,s.rv[i],s.rv[j]);
        ++starchecks;
        if(!ap(z,38))keep[s.a].insert(s.mask);
    }
}
void dfs(int i){
    if(stopped)return;
    ++nodes;
    if((nodes&4095)==0 && Clock::now()>deadline){stopped=true;return;}
    if(i==30){checkword();return;}
    for(int r=0;r<6;++r){
        if(cnt[r]>=(i<m?H[r]:5))continue;
        bool can=true;
        for(int s=0;s<6 && can;++s)if(r!=s){
            int a=min(r,s),b=max(r,s);
            can=allowed[a][b][2*code[a][b]+(r==b)];
        }
        if(!can)continue;
        for(int s=0;s<6;++s)if(s!=r){
            int a=min(r,s),b=max(r,s);
            code[a][b]=2*code[a][b]+(r==b);
        }
        ++cnt[r];word[i]=r;dfs(i+1);--cnt[r];
        for(int s=0;s<6;++s)if(s!=r)code[min(r,s)][max(r,s)]/=2;
    }
}
int main(){
    int nH;cin>>nH;
    // Read the exact necessary single-outsider gap/side domain, independently
    // generated below from the two-rank projections. Enumerate only stars
    // in those domains; do not identify SAT rank layouts with colourings.
    for(int hno=0;hno<nH;++hno){
        m=0;for(int &x:H){cin>>x;m+=x;}
        for(int r=0;r<6;++r)for(int s=r+1;s<6;++s){
            fill(begin(allowed[r][s]),end(allowed[r][s]),false);
            code[r][s]=1;
            int k;cin>>k;
            while(k--){int z;cin>>z;while(z){allowed[r][s][z]=true;z/=2;}}
        }
        U gapdom[2][2];for(auto &row:gapdom)for(auto &x:row)cin>>x;
        stars.clear();
        for(int a=0;a<38;++a){
            int cut=37-a;
            if(cut<m || cut-m>7)continue;
            auto gen=[&](auto &&self,int t,int j,U mask)->void{
                if(t==cut && t-j!=m)return;
                if(j+37-t<7 || t-j>30)return;
                if(t==37){
                    if(j!=7)return;
                    Star s{};s.a=a;s.mask=mask;
                    int ri=0;
                    for(int i=0;i<37;++i){
                        int u=(a+1+i)%38;
                        if(!(mask>>i&1)){s.rv[ri++]=u;continue;}
                        edge(s.blue,a,u);
                        for(int k=0;k<37;++k)
                            if((i<15?k<i:k>i) && !(mask>>k&1))
                                edge(s.blue,u,(a+1+k)%38);
                    }
                    if(!ap(s.blue,38)){
                        allraw[a].insert(mask);
                        stars.push_back(s);
                    }
                    return;
                }
                self(self,t+1,j,mask);
                int p=t-j,pre=t<cut;
                if(j<7 && ((gapdom[pre][0]|gapdom[pre][1])>>p&1)){
                    // Verify that the side used above is uniquely determined.
                    if((gapdom[pre][int(!(t<15))]>>p)&1){cerr<<"ambiguous side";exit(2);}
                    self(self,t+1,j+1,mask|(ONE<<t));
                }
            };
            gen(gen,0,0,0);
        }
        leaves=valid=nodes=onechecks=starchecks=0;stopped=false;
        deadline=Clock::now()+chrono::milliseconds(4200);
        if(!stars.empty())dfs(0);
        if(stopped)for(auto &s:stars)pending[s.a].insert(s.mask);
        cout<<"cut ";for(int x:H)cout<<x;
        cout<<" stars "<<stars.size()<<" complete "<<!stopped<<" rank words "<<leaves
            <<" AP-free "<<valid<<" combined tests "<<starchecks<<endl;
    }
    for(int a=0;a<38;++a){
        auto upper=keep[a];upper.insert(pending[a].begin(),pending[a].end());
        cout<<"star "<<a+1<<" prior "<<allraw[a].size()<<" surviving ["
            <<keep[a].size()<<","<<upper.size()<<"]"<<endl;
    }
    for(int a=0;a<38;a+=2){
        unsigned long long q[2][2]{};
        for(int j=0;j<2;++j){
            auto u=keep[a+j];u.insert(pending[a+j].begin(),pending[a+j].end());
            for(U x:u)++q[j][(x>>(j?36:0))&1];
        }
        cout<<"pair "<<a/2+1<<" red/blue local ceilings "
            <<q[0][0]*q[1][0]<<" "<<q[0][1]*q[1][1]<<endl;
    }
}
'''

# Recompute the outsider domains used to generate the candidate stars.
# Only mandatory edges are tested, in actual linear rather than cyclic order.
sig = defaultdict(set)
tests = 0
for (h,k),ws in W.items():
    c=h+k
    for w in ws:
        for g in range(11):
            p=w[:g].count(0)
            for pre in (0,1):
                if (pre and g>c) or (not pre and g<c):continue
                cyc=[-2]+list(range(g))+[-1]+list(range(g,10))
                i=1+c+pre
                seq=cyc[i:]+cyc[:i]
                for early in (0,1):
                    B=[0]*12
                    for i,j in combinations(range(12),2):
                        x,y=sorted((seq[i],seq[j]))
                        if (y==-1 if x==-2 else ((y<g)==bool(early)) if x==-1 else w[x]>=w[y]):
                            B[i]|=1<<j
                    active=B[:]
                    for t in range(4):
                        if t%2:
                            active=[row&((1<<(a.bit_length()-1))-1) if a else 0
                                    for row,a in zip(B,active)]
                        else:
                            seen=0
                            nxt=[]
                            for row,a in zip(B,active):
                                nxt.append(row&seen)
                                seen|=a
                            active=nxt
                    tests+=1
                    if not any(active):sig[h,k,pre,early].add((p,g-p))
parts=[tuple(reversed(t)) for t in combinations_with_replacement(range(6),6)]
rp=list(combinations(range(6),2))
data=[str(len(Hs))]
for H in sorted(Hs,key=lambda h:(min(sum(h),30-sum(h)),h)):
    data.extend(map(str,H))
    for r,s in rp:
        ws=W[H[r],H[s]]
        data.append(str(len(ws)))
        for w in sorted(ws):
            data.append(str(int("1"+"".join(map(str,w)),2)))
    for pre in (0,1):
        for early in (0,1):
            gaps={sum(P) for P in parts
                  if all((p<=h if pre else p>=h) for p,h in zip(P,H))
                  and all((P[r],P[s]) in sig[H[r],H[s],pre,early] for r,s in rp)}
            data.append(str(sum(1<<p for p in gaps)))
print("single-outsider projections on rank-only viable words",tests,flush=True)
with TemporaryDirectory() as d:
    src=Path(d)/"ranks.cpp"
    exe=Path(d)/"ranks"
    src.write_text(cpp)
    compiler=shutil.which("c++") or shutil.which("g++")
    if compiler is None: raise RuntimeError("C++ compiler unavailable")
    subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(data),text=True,check=True,timeout=260)
```
