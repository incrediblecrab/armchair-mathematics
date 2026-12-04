```python
from itertools import permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, subprocess, zlib, base64
import networkx as nx

# Remaining order-13 case: R has no internal fold. Root R at a vertex a
# of maximum INTERNAL degree D. Fix Y=R-N[a] and the entire multiset of
# traces on Y before choosing any edges inside N(a). This makes it possible
# to reject a branch even with the robber given all still-undecided edges
# and the cops given none. Use atlas indices, not run-dependent branch IDs.
data=[]
for aid,H in enumerate(nx.graph_atlas_g()):
    h=len(H)
    if not 4<=h<=7 or min(dict(H.degree()).values())==0: continue
    hard=[C for C in nx.connected_components(H) if not nx.is_chordal(H.subgraph(C))]
    if not hard: continue
    assert len(hard)==1
    rows=[sum(1<<j for j in H[i]) for i in range(h)]
    autos=[p for p in permutations(range(h)) if all(
        rows[p[i]]==sum(1<<p[j] for j in H[i]) for i in range(h))]
    data.append(" ".join(map(str,[aid,h,sum(1<<i for i in hard[0]),*rows,len(autos)])))
    data.extend(" ".join(map(str,p)) for p in autos)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,16>;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
bool path(const A&a,int u,int f,int l){
    if(l==1)return a[u]&~f;
    EACH(i,a[u]&~f)if(path(a,i,f|a[u]|bit(u),l-1))return true;
    return false;
}
bool bad(const A&a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))if(path(a,u,a[b]|bit(b)|a[c]|bit(c),3))return true;
    }return false;
}
int spread(const A&a,int s){int q=s;EACH(b,s)q|=a[b];return q;}
bool one(const A&a,int n,int f){
    int t[16],u[16];for(int i=0;i<n;i++)if(!(t[i]=f&~(a[i]|bit(i))))return false;
    for(;;){
        for(int i=0;i<n;i++)u[i]=spread(a,t[i]);
        bool ch=false;
        for(int i=0;i<n;i++){int s=t[i];EACH(j,a[i]|bit(i))s&=u[j];
            if(!s)return false;ch|=s!=t[i];t[i]=s;}
        if(!ch)return true;
    }
}
const int m=13,F=(1<<m)-1;
bool two(const A&a,const A&rob){
    int t[13][13],u[13][13],w[13][13];A N=a;
    for(int i=0;i<m;i++)N[i]|=bit(i);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(!(t[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<m;i++)for(int j=i;j<m;j++)u[i][j]=u[j][i]=spread(rob,t[i][j]);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            int s=F;EACH(k,N[i])s&=u[k][j];w[i][j]=s;}
        bool ch=false;
        for(int i=0;i<m;i++)for(int j=i;j<m;j++){int s=t[i][j];
            EACH(k,N[j])s&=w[i][k];if(!s)return false;
            ch|=s!=t[i][j];t[i][j]=t[j][i]=s;}
        if(!ch)return true;
    }
}
struct Y{int id,h,hard;A rows{};vector<vector<int>> maps;};
vector<Y> ys;int h,D,hard,id,pairOK[128][128],tr[8],load[8];vector<int> masks;
vector<vector<int>> maps;A a;long long multis,relaxed,leaves,tough,work;
auto start=chrono::steady_clock::now();bool stopped=false;
bool due(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>239;}
void edge(A&b,int i,int j){b[i]^=bit(j);b[j]^=bit(i);}
void add(A&b,int i,int s){EACH(j,s)edge(b,i,j);}
bool nofold(const A&b,int n){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(i!=j && !(b[i]&~(b[j]|bit(j))))return false;
    return true;
}
bool conn(const A&b,int n){
    int s=1;while(true){int t=spread(b,s);if(t==s)return pc(t)==n;s=t;}
}
bool allpark(const A&b){
    for(int i=0;i<m;i++){
        int y=F&~(b[i]|bit(i));bool survives=false;
        while(y){int p=y&-y;for(;;){int q=spread(b,p)&y;if(q==p)break;p=q;}
            y^=p;if(pc(p)>=4&&one(b,m,p)){survives=true;break;}}
        if(!survives)return false;
    }return true;
}
void edges(A&lo,A&hi,int k){
    if(stopped)return;
    if((++work&4095)==0&&due()){stopped=true;return;}
    if(k==D){
        if(!nofold(lo,m))return;
        leaves++;
        if(allpark(lo)&&two(lo,lo)){
            tough++;cout<<"K "<<D<<" "<<id;for(int i=0;i<m;i++)cout<<" "<<lo[i];cout<<"\n";
        }return;
    }
    int i=h+1+k,unc=(hi[i]^lo[i])&(bit(i)-1),deg=pc(lo[i]);
    for(int s=unc;;s=(s-1)&unc){
        if(deg+pc(s)<=D){
            bool ok=true;EACH(j,s)if(pc(lo[j])>=D)ok=false;
            if(ok){
                add(lo,i,s);add(hi,i,unc^s);
                // Among equal trace classes the interchangeable B vertices
                // can be sorted lexicographically by neighborhoods ignoring
                // the two diagonal positions (lex-min adjacency labeling).
                // Compare only fixed columns strictly BEFORE both indices.
                for(int l=0;l<=k&&ok;l++)for(int r=l+1;r<=k&&tr[r]==tr[l];r++){
                    int u=h+1+l,v=h+1+r,x=(lo[u]^lo[v])&(bit(u)-1);
                    if(x && (lo[u]&(x&-x)))ok=false;
                }
                // A P6 on the prefix is immutable; only undecided B-B
                // edges OUTSIDE the prefix might remove other paths.
                A prefix=lo;int N=bit(i+1)-1;
                for(int j=0;j<=i;j++)prefix[j]&=N;
                if(ok&&!bad(prefix,i)&&one(lo,m,hard)){
                    if(k+1==D || k+2<D || two(lo,hi))edges(lo,hi,k+1);
                }
                add(hi,i,unc^s);add(lo,i,s);
            }
        }
        if(!s||stopped)break;
    }
}
void multi(int k,int lb){
    if(stopped)return;
    if((++work&4095)==0&&due()){stopped=true;return;}
    if(k==D){
        // Entire adjacency of Y is now known, including its witnesses.
        A lo=a;
        for(int j=0;j<D;j++)add(lo,h+1+j,bit(h)|tr[j]);
        if(!conn(lo,m))return;
        for(int i=0;i<h;i++)for(int j=0;j<=h;j++)
            if(i!=j&&!(lo[i]&~(lo[j]|bit(j))))return;
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)
            if(pairOK[tr[j]][tr[l]]==2)edge(lo,h+1+j,h+1+l);
        A hi=lo;
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)
            if(pairOK[tr[j]][tr[l]]==3 && pc(lo[h+1+j])<D && pc(lo[h+1+l])<D)
                edge(hi,h+1+j,h+1+l);
        for(int i=0;i<m;i++)if(pc(lo[i])>D)return;
        // A missing witness must be possible in SOME completion.
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)
            if(i!=j&&!(hi[i]&~(lo[j]|bit(j))))return;
        multis++;
        if(!one(lo,m,hard)||!two(lo,hi))return;
        relaxed++;edges(lo,hi,0);return;
    }
    for(int j=lb;j<int(masks.size());j++){
        int s=masks[j];bool ok=true;
        EACH(i,s)if(load[i]>=D)ok=false;
        for(int i=0;i<k;i++)if(!pairOK[tr[i]][s])ok=false;
        if(!ok)continue;tr[k]=s;
        for(auto& f:maps){
            int t[8];for(int i=0;i<=k;i++)t[i]=f[tr[i]];
            sort(t,t+k+1);
            if(lexicographical_compare(t,t+k+1,tr,tr+k+1)){ok=false;break;}
        }
        if(!ok)continue;
        EACH(i,s)load[i]++;multi(k+1,j);EACH(i,s)load[i]--;
        if(stopped)return;
    }
}
int main(){
    cout.setf(ios::unitbuf);Y y;
    while(cin>>y.id>>y.h>>y.hard){
        y.rows={};y.maps.clear();for(int i=0;i<y.h;i++)cin>>y.rows[i];
        int z;cin>>z;while(z--){int p[8];for(int i=0;i<y.h;i++)cin>>p[i];
            vector<int> f(bit(y.h));for(int s=1;s<bit(y.h);s++)
                f[s]=f[s&(s-1)]|bit(p[__builtin_ctz(s)]);
            y.maps.push_back(move(f));}
        ys.push_back(y);
    }
    for(D=5;D<=8;D++){
        h=m-1-D;int done=0;multis=relaxed=leaves=tough=work=0;
        for(auto& b:ys)if(b.h==h){
            id=b.id;hard=b.hard;a=b.rows;maps=b.maps;
            bool ok=true;for(int i=0;i<h;i++){load[i]=pc(a[i]);if(load[i]>D||bad(a,i))ok=false;}
            if(ok){
                masks.clear();
                for(int s=1;s<bit(h);s++)if(pc(s)<D){
                    A c=a;add(c,h+1,bit(h)|s);
                    if(!bad(c,h+1)&&!bad(c,h)&&one(c,h+2,hard))masks.push_back(s);}
                for(int s:masks)for(int t:masks)if(t>=s){
                    int flags=0;for(int e=0;e<2;e++){
                        A c=a;add(c,h+1,bit(h)|s);add(c,h+2,bit(h)|t|(e<<(h+1)));
                        if(!bad(c,h+2)&&one(c,h+3,hard))flags|=bit(e);}
                    pairOK[s][t]=pairOK[t][s]=flags;
                }
                multi(0,0);
            }
            if(stopped){cout<<"PARTIAL D="<<D<<" completed_Y="<<done
                <<" first_incomplete_atlas_id="<<id<<" no exclusion for this id or later\n";return 0;}
            done++;
        }
        cout<<"DONE D="<<D<<" Y="<<done<<" multisets="<<multis<<" relaxed="<<relaxed
            <<" irreducible_leaves="<<leaves<<" resistant_presentations="<<tough<<"\n";
    }cout<<"END m13 internal irreducible kernel inventory\n";
}
'''
with TemporaryDirectory() as td:
    exe=str(Path(td)/"trace")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    p=subprocess.run([exe],input="\n".join(data),text=True,stdout=subprocess.PIPE,
                     timeout=260,check=True)
seen={}
for line in p.stdout.splitlines():
    if not line.startswith("K "):
        print(line)
        continue
    _,d,aid,*r=line.split()
    A=tuple(map(int,r))
    H=nx.Graph()
    H.add_nodes_from(range(13))
    H.add_edges_from((i,j) for i in range(13) for j in range(i) if A[i]>>j&1)
    assert nx.is_connected(H)
    sig=(int(d),tuple(sorted(dict(H.degree()).values())),sum(nx.triangles(H).values()))
    group=seen.setdefault(sig,[])
    if not any(nx.is_isomorphic(H,J) for J,_ in group):
        group.append((H,A))
rows=sorted(A for group in seen.values() for _,A in group)
blob=b"".join(s.to_bytes(2,"little") for A in rows for s in A)
print("distinct kernels by D",dict(Counter(max(map(int.bit_count,A)) for A in rows)))
print("kernel archive: sorted rows, uint16 little-endian, 13 per record, zlib/base85",
      "sha256",hashlib.sha256(blob).hexdigest(),
      base64.b85encode(zlib.compress(blob,9)).decode())
```
