```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

# Exhaust all 13-label orders, then Wagner orders with at most two runs
# per label. Place a whole label at a time; every projection of an
# avoiding word must itself avoid both orientations.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using U=uint64_t;
using W=array<int,33>;
struct P {int i,j,k;}; // k copies in gap i; remaining copies in gap j
using Dom=array<vector<P>,13>;
int q,n,a,wt[13],blue[13][13];
long long nodes,checks;
bool hit,expired;
Clock::time_point deadline;

bool bad(const W& w,int s){
    ++checks;
    if(s<a)return false;
    if(s==a){
        for(int rev=0;rev<2;++rev){
            bool ok=true;
            int last=rev?s-1:0;
            for(int t=1;t<s && ok;++t){
                int v=(t&1)?s-1-t/2:t/2;
                if(rev)v=s-1-v;
                ok=!blue[w[last]][w[v]];
                last=v;
            }
            if(ok)return true;
        }
        return false;
    }
    U pos[13]={},deny[13]={},e[33],l[33],r[33];
    for(int i=0;i<s;++i)pos[w[i]]|=U(1)<<i;
    for(int x=0;x<q;++x)if(pos[x])
        for(int y=0;y<q;++y)if(blue[x][y])deny[x]|=pos[y];
    U all=(U(1)<<s)-1;
    for(int i=0;i<s;++i)
        l[i]=r[i]=e[i]=(~deny[w[i]])&all&(~U(0)<<(i+1));
    for(int k=3;k<=a;++k){
        U tail=r[s-k+1],any=0;
        for(int i=s-k;i>=0;--i){
            U ol=l[i],orr=r[i];
            l[i]=e[i]&tail;
            r[i]=e[i]&((ol | (U(0)-ol))<<1);
            tail|=orr;
            any|=l[i]|r[i];
        }
        if(!any)return false;
    }
    return true;
}
bool slow(const W& w,int s){
    int l[33][33]={},r[33][33]={},m=0;
    for(int i=0;i<s;++i)l[i][i]=r[i][i]=1;
    for(int g=1;g<s;++g)
        for(int i=0;i+g<s;++i){
            int j=i+g;
            l[i][j]=l[i][j-1]; r[i][j]=r[i+1][j];
            if(!blue[w[i]][w[j]]){
                l[i][j]=max(l[i][j],1+r[i+1][j]);
                r[i][j]=max(r[i][j],1+l[i][j-1]);
            }
            m=max({m,l[i][j],r[i][j]});
        }
    return m>=a;
}
void put(const W& w,int s,int x,P p,W& v){
    int t=0;
    for(int g=0;g<=s;++g){
        if(g==p.i)for(int z=0;z<p.k;++z)v[t++]=x;
        if(g==p.j)for(int z=p.k;z<wt[x];++z)v[t++]=x;
        if(g<s)v[t++]=w[g];
    }
}
void placements(vector<P>& d,int lo,int hi,int m){
    for(int i=lo;i<=hi;++i){
        d.push_back({i,i,m});
        for(int j=i+1;j<=hi;++j)
            for(int k=1;k<m;++k)d.push_back({i,j,k});
    }
}
void dfs(const W& w,int s,Dom& d){
    if(expired||hit)return;
    ++nodes;
    if((nodes&127)==0 && Clock::now()>=deadline){expired=true;return;}
    if(s==n){
        hit=true;
        cout<<"CANDIDATE "<<q<<" "<<a<<" "<<n<<" word";
        for(int i=0;i<s;++i)cout<<" "<<w[i];
        cout<<endl;return;
    }
    int nr[13]={},split[33];
    fill(split,split+s+1,-1);
    for(int i=0;i<s;++i){
        if(!i || w[i]!=w[i-1])++nr[w[i]];
        else split[i]=w[i];
    }
    vector<int> xs;
    for(int x=0;x<q;++x)if(!nr[x])xs.push_back(x);
    sort(xs.begin(),xs.end(),[&](int x,int y){
        return d[x].size()!=d[y].size()?d[x].size()<d[y].size():x<y;
    });
    W v{};
    int pick=-1,small=100000;
    for(int x:xs){
        auto &vx=d[x];size_t t=0;
        for(P p:vx){
            int f=split[p.i],g=split[p.j];
            if((f>=0 && nr[f]>=2)||(g>=0 && nr[g]>=2))continue;
            if(p.i!=p.j && f>=0 && f==g)continue;
            put(w,s,x,p,v);
            if(!bad(v,s+wt[x]))vx[t++]=p;
        }
        vx.resize(t);
        if(!t)return;
        if((int)t<small){pick=x;small=t;}
    }
    for(P p:d[pick]){
        int lo[33],hi[33],t=0;
        for(int i=0;i<=s;++i){
            lo[i]=i+t;
            if(i==p.i)t+=p.k;
            if(i==p.j)t+=wt[pick]-p.k;
            hi[i]=i+t;
        }
        put(w,s,pick,p,v);
        Dom next;
        for(int x:xs)if(x!=pick){
            auto &vx=next[x];
            for(P h:d[x]){
                if(h.i==h.j)
                    placements(vx,lo[h.i],hi[h.i],wt[x]);
                else
                    for(int i=lo[h.i];i<=hi[h.i];++i)
                        for(int j=lo[h.j];j<=hi[h.j];++j)
                            vx.push_back({i,j,h.k});
            }
        }
        dfs(v,s+wt[pick],next);
        if(expired||hit)return;
    }
}
int main(){
    int cases;cin>>cases;
    auto start=Clock::now();
    for(int c=0;c<cases;++c){
        int id,h,aut;cin>>id>>q>>a>>h>>aut;
        n=0;
        for(int x=0;x<q;++x){cin>>wt[x];n+=wt[x];}
        for(int i=0;i<q;++i)for(int j=0;j<q;++j)cin>>blue[i][j];
        vector<int> anchor;
        for(int t=0;t<h;++t){
            int x;cin>>x;anchor.insert(anchor.end(),wt[x],x);
        }
        vector<vector<int>> maps(aut,vector<int>(q));
        for(auto &b:maps)for(int &x:b)cin>>x;
        deadline=start+chrono::seconds(q==13?195:271);
        if(Clock::now()>=deadline){cout<<"SKIPPED "<<id<<endl;continue;}
        sort(anchor.begin(),anchor.end());
        int s=anchor.size();
        vector<vector<int>> roots;int orders=0;
        do{
            int nr[13]={};
            for(int i=0;i<s;++i)if(!i || anchor[i]!=anchor[i-1])++nr[anchor[i]];
            if(*max_element(nr,nr+q)>2)continue;
            ++orders;bool canon=true;
            for(auto &b:maps){
                vector<int> v;
                for(int x:anchor)v.push_back(b[x]);
                if(v<anchor){canon=false;break;}
                reverse(v.begin(),v.end());
                if(v<anchor){canon=false;break;}
            }
            if(canon)roots.push_back(anchor);
        }while(next_permutation(anchor.begin(),anchor.end()));
        mt19937 gen(470705+id);
        for(int test=0;test<150;++test){
            int len=a-2+gen()%(n-a+3);W v{};
            for(int i=0;i<len;++i)v[i]=gen()%q;
            if(bad(v,len)!=slow(v,len))return 2;
        }
        shuffle(roots.begin(),roots.end(),gen);
        nodes=checks=0;expired=hit=false;int done=0;
        for(auto &root:roots){
            if(Clock::now()>=deadline){expired=true;break;}
            Dom d;W w{};
            copy(root.begin(),root.end(),w.begin());
            for(int x=0;x<q;++x)if(find(root.begin(),root.end(),x)==root.end())
                placements(d[x],0,s,wt[x]);
            dfs(w,s,d);
            if(hit||expired)break;
            ++done;
        }
        cout<<"RESULT "<<id<<" q "<<q<<" clique "<<s<<" roots "<<done<<"/"<<roots.size()
            <<" anchor_orders "<<orders<<" nodes "<<nodes<<" checks "<<checks
            <<" complete "<<(!expired&&!hit)<<" candidate "<<hit<<endl;
        if(hit)break;
    }
}
'''
def make(q, diff, weights, group, id_):
    blue = [[int((x-y)%q in diff) for y in range(q)] for x in range(q)]
    assert not any(blue[i][j] and blue[j][k] and blue[i][k]
                   for i,j,k in it.combinations(range(q),3))
    group = [p for p in group if all(weights[p[x]]==weights[x] for x in range(q))]
    options = []
    for h in range(1,5):
        for c in it.combinations(range(q),h):
            if any(blue[x][y] for x,y in it.combinations(c,2)):
                continue
            st = [p for p in group if set(p[x] for x in c)==set(c)]
            power = sum(weights[x] for x in c)
            key = (power,len({tuple(p[x] for x in c) for p in st}),
                   -sum(min(4,sum(weights[y]*blue[x][y] for y in c))
                        for x in range(q) if x not in c))
            options.append((key,c,st))
    key,c,st = max(options,key=lambda t:t[0])
    a = 9 if q==13 else 14
    assert sum(weights)==5*(a-1)//2
    data = [id_,q,a,len(c),len(st),*weights,*it.chain.from_iterable(blue),*c,
            *it.chain.from_iterable(st)]
    return -key[0],id_," ".join(map(str,data))

q=13
diff=(1,5,8,12)
maps=[tuple((h*x+t)%q for x in range(q)) for h in diff for t in range(q)]
sets=set(it.combinations(range(q),7))
jobs=[]
while sets:
    s=min(sets)
    orbit={tuple(sorted(p[x] for x in s)) for p in maps}
    sets-=orbit
    jobs.append(make(q,diff,[1+int(x in s) for x in range(q)],maps,len(jobs)))
assert len(jobs)==38
jobs.sort()
maps8=[tuple((h*x+t)%8 for x in range(8)) for h in (1,7) for t in range(8)]
jobs.append(make(8,(1,4,7),[4]*8,maps8,38))
compiler=next(p for x in ("c++","g++","clang++") if (p:=shutil.which(x)))
with tempfile.TemporaryDirectory() as td:
    p=Path(td)/"orders.cpp"
    p.write_text(src)
    exe=str(Path(td)/"orders")
    subprocess.run([compiler,"-std=c++17","-O3",str(p),"-o",exe],check=True)
    out=subprocess.run([exe],input=str(len(jobs))+"\n"+"\n".join(z[2] for z in jobs),
                       text=True,stdout=subprocess.PIPE,check=True).stdout
print(out,flush=True)
lines=[s.split() for s in out.splitlines() if s.startswith("RESULT")]
print("Completed 13-label doubled-set orbits, by clique size:",
      sorted(Counter(int(s[5]) for s in lines if s[3]=="13" and s[-3]=="1").items()))
for text in out.splitlines():
    if not text.startswith("CANDIDATE"):
        continue
    tok=text.split()
    q,a,n=map(int,tok[1:4])
    w=list(map(int,tok[5:]))
    assert len(w)==n
    diff=(1,4,7) if q==8 else (1,5,8,12)
    red=lambda x,y:(x-y)%q not in diff
    # Fixed-length counts with arbitrary-precision integers and no bitsets.
    def count(w):
        R=L=[[int(i<=j) for j in range(n)] for i in range(n)]
        for k in range(2,a+1):
            D,F=[[0]*n for _ in w],[[0]*n for _ in w]
            for g in range(k-1,n):
                for i in range(n-g):
                    j=i+g
                    D[i][j]=D[i][j-1]+red(w[i],w[j])*R[i+1][j]
                    F[i][j]=F[i+1][j]+red(w[i],w[j])*L[i][j-1]
            L,R=D,F
        return sum(row[-1] for row in L),sum(R[0])
    counts=count(w)
    triangles=sum(all(not red(x,y) for x,y in it.combinations(s,2))
                  for s in it.combinations(w,3))
    print("Independent certificate (direct,reflected,blue triangles):",*counts,triangles)
    assert (*counts,triangles)==(0,0,0)
```
