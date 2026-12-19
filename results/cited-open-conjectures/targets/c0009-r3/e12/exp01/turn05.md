```python
import itertools
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path

# Widen only the site multiplicities: keep the same eleven sites, radius two,
# target orders, and window model. Enumerate deficits of consecutive red
# triples rather than guessing weights. Search common prefixes of the
# insertion trees once, and reuse infeasible submultisets across profiles.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <vector>
using namespace std;
using W=array<int,11>;
using Clock=chrono::steady_clock;
int a,k,N,blue[11],red[14][14],nonnegative;
int seq[]={3,10,4,9,5,8,6,7},word[9][36];
vector<W> weights,cores;
set<W> done;
map<int,bool> support_ok;
long long trials;
bool interrupted,found;
Clock::time_point deadline;

W flip(W t){W u;for(int i=0;i<11;i++)u[i]=t[(13-i)%11];return u;}
W rooted(W t){return min(t,flip(t));}
W orbit(W t){
    W ans=t;
    for(int i=0;i<11;i++){ans=min(ans,rooted(t));rotate(t.begin(),t.begin()+1,t.end());}
    return ans;
}
int support(W t){
    for(auto &x:t)x=(x>0);
    t=orbit(t);int m=0;for(int i=0;i<11;i++)m|=t[i]<<i;return m;
}
void make_weights(W &h,int i,int left){
    if(i<10){for(int v=0;v<=left;v++){h[i]=v;make_weights(h,i+1,left-v);}return;}
    h[i]=left;W t;int sum=0,m=0;
    for(int j=0;j<11;j++){
        // Four disjoint-in-the-lift triples cover all sites, and j twice.
        t[j]=4*k-N-h[j]-h[(j+3)%11]-h[(j+6)%11]-h[(j+9)%11];
        if(t[j]<0)return;
        sum+=t[j];
    }
    assert(sum==N);
    for(int j=0;j<11;j++){
        assert(t[j]+t[(j+1)%11]+t[(j+2)%11]==k-h[j]);
        for(int l=0;l<j;l++)if(blue[j]&(1<<l))m+=t[j]*t[l];
    }
    ++nonnegative;
    int x=N-a+2;
    if(m>=x*(x-1)/2)weights.push_back(t);
}
bool window(const vector<int>&w){
    for(int f=w[0]-2;f<=w[0];f++){
        int p=f;
        for(int x:w){int q=((x-p)%11+11)%11;p+=max(0,q-2);}
        if(p<=f+11)return true;
    }
    return false;
}
bool blue_insert(const vector<int>&w,int gap,int z){
    int one=0,two=0,n=w.size();
    for(int i=0;i<n;i++){
        int x=w[(gap+i)%n],bit=1<<x;
        if((blue[z]&bit)&&(blue[x]&two))return false;
        if(blue[x]&one)two|=bit;
        if(blue[z]&bit)one|=bit;
    }
    return true;
}
void skeleton(const vector<int>&sites,vector<int>&w,long long &cnt,long long &exc){
    int n=w.size();
    if(n==(int)sites.size()){
        ++cnt;
        if(!window(w)){
            reverse(w.begin(),w.end());if(!window(w))++exc;reverse(w.begin(),w.end());
        }
        return;
    }
    int z=sites[n];
    for(int j=1;j<=n;j++)if(blue_insert(w,j,z)){
        w.insert(w.begin()+j,z);skeleton(sites,w,cnt,exc);w.erase(w.begin()+j);
    }
}
void classify(int mask){
    if(support_ok.count(mask))return;
    vector<int>s;for(int j=0;j<11;j++)if(mask&(1<<j))s.push_back(j);
    vector<int>w={s[0]};long long count=0,exc=0;skeleton(s,w,count,exc);
    bool swaps=true;
    for(int x:s)for(int delta=9;delta<=13;delta++)if(mask&(1<<((x+delta)%11))){
        bool between=false;
        for(int d=3;d<=delta-3;d++)if(mask&(1<<((x+d)%11)))between=true;
        if(!between)swaps=false;
    }
    support_ok[mask]=(exc==0 && swaps);
    printf("support=%03x single-copy circles=%lld nonwindow-in-both-directions=%lld swap-closure=%d\n",
           mask,count,exc,int(swaps));fflush(stdout);
}

bool le(const W&u,const W&v){for(int i=0;i<11;i++)if(u[i]>v[i])return false;return true;}
bool killed(const W&t){for(auto &u:cores)if(le(u,t))return true;return false;}
void add_core(W t){
    if(killed(t))return;
    cores.erase(remove_if(cores.begin(),cores.end(),[&](const W&u){return le(t,u);}),cores.end());
    cores.push_back(t);
}
struct Node{int child[6]={};bool alive=false;};
vector<Node> tree;
bool bad(const int*s,int n){
    int row[36];fill(row,row+n,1);
    for(int j=1;j<n;j++){
        int col=1;
        for(int i=j-1;i>=0;i--)if(red[s[i]][s[j]]){
            int f=1+col,g=1+row[i];
            if(f>=a || g>=a)return true;
            row[i]=max(row[i],f);col=max(col,g);
        }
    }
    return false;
}
void visit(int,int,int);
void ins(int d,int child,int n,int z,int lo,int hi,int left,int *g,int used){
    if(left){
        for(int j=lo;j<=hi && !interrupted && !found;j++){
            g[used]=j;ins(d,child,n,z,j,hi,left-1,g,used+1);
        }
    }else{
        int pos=0,prev=0;
        for(int j=0;j<used;j++){
            int len=g[j]-prev;
            memcpy(word[d+1]+pos,word[d]+prev,len*sizeof(int));
            pos+=len;word[d+1][pos++]=z;prev=g[j];
        }
        memcpy(word[d+1]+pos,word[d]+prev,(n-prev)*sizeof(int));
        visit(d+1,child,n+used);
    }
}
void visit(int d,int node,int n){
    ++trials;
    if((trials&32767)==0 && Clock::now()>deadline){interrupted=true;return;}
    if(bad(word[d],n))return;
    tree[node].alive=true;
    if(d==8){
        assert(n==N);found=true;printf("CANDIDATE %d ",a);
        for(int j=0;j<n;j++)putchar("0123456789A"[word[d][j]%11]);
        puts("");fflush(stdout);return;
    }
    int z=seq[d],lo=0,hi=n,gaps[6];
    for(int j=0;j<n;j++){
        if(word[d][j]<=z-3)lo=j+1;
        if(word[d][j]>=z+3)hi=min(hi,j);
    }
    for(int q=0;q<6 && !interrupted && !found;q++)
        if(tree[node].child[q])ins(d,tree[node].child[q],n,z,lo,hi,q,gaps,0);
}
void learn(int d,int node,W t){
    if(!tree[node].alive){if(d<8){add_core(t);add_core(flip(t));}return;}
    if(d==8)return;
    for(int q=0;q<6;q++)if(tree[node].child[q]){
        t[seq[d]]=q;learn(d+1,tree[node].child[q],t);
    }
}
void run(Clock::time_point limit){
    k=a-1;N=7*k/2;W h={};weights.clear();cores.clear();done.clear();
    nonnegative=0;trials=0;interrupted=found=false;deadline=limit;
    make_weights(h,0,11*k-3*N);
    set<W> roots,orbits;
    for(auto t:weights){roots.insert(rooted(t));orbits.insert(orbit(t));classify(support(t));}
    map<array<int,3>,vector<W>> groups;
    for(auto t:roots)groups[{t[0],t[1],t[2]}].push_back(t);
    printf("a=%d n=%d nonnegative=%d density-eligible=%zu dihedral-orbits=%zu rooted-reversal-classes=%zu\n",
           a,N,nonnegative,weights.size(),orbits.size(),roots.size());fflush(stdout);
    vector<array<int,3>> keys;for(auto &p:groups)keys.push_back(p.first);
    sort(keys.begin(),keys.end(),[](auto u,auto v){
        int su=u[0]+u[1]+u[2],sv=v[0]+v[1]+v[2];
        return su!=sv?su<sv:u<v;
    });
    for(auto key:keys){
        if(Clock::now()>deadline){interrupted=true;break;}
        tree.clear();tree.emplace_back();vector<W> fresh;
        for(auto t:groups[key])if(!killed(t)){
            fresh.push_back(t);int j=0;
            for(int z:seq){
                int q=t[z];assert(q>=0&&q<6);
                if(!tree[j].child[q]){
                    int jj=tree.size();tree[j].child[q]=jj;tree.emplace_back();
                }
                j=tree[j].child[q];
            }
        }
        if(fresh.empty())continue;
        int b[16],n=0;W t={};
        for(int z=0;z<3;z++){t[z]=key[z];for(int j=0;j<key[z];j++)b[n++]=z;}
        do{
            for(int cut=0;cut<=n && !interrupted && !found;cut++){
                for(int j=0;j<n;j++)word[0][j]=b[j]+(j<cut?0:11);
                visit(0,0,n);
            }
            if(interrupted||found)break;
        }while(next_permutation(b,b+n));
        if(interrupted||found)break;
        learn(0,0,t);
        done.insert(fresh.begin(),fresh.end());
    }
    int rooted_done=0,win=0,all=0,pos=0,posall=0;
    for(auto t:roots)rooted_done+=done.count(t)||killed(t);
    for(auto t:orbits){
        bool complete=true,positive=*min_element(t.begin(),t.end())>0;
        for(int i=0;i<11;i++){
            W u=rooted(t);
            if(!done.count(u) && !killed(u))complete=false;
            rotate(t.begin(),t.begin()+1,t.end());
        }
        win+=complete;all+=complete&&support_ok[support(t)];pos+=positive;
        posall+=positive&&complete&&support_ok[support(t)];
    }
    printf("RESULT a=%d stopped=%d found=%d DP-tests=%lld cores=%zu rooted-excluded=%d/%zu window-orbits-excluded=%d/%zu unrestricted-order-orbits-excluded=%d/%zu positive-orbits-excluded=%d/%d\n",
           a,int(interrupted),int(found),trials,cores.size(),rooted_done,roots.size(),
           win,orbits.size(),all,orbits.size(),posall,pos);fflush(stdout);
}
int main(){
    auto start=Clock::now();
    for(int i=0;i<14;i++)for(int j=0;j<14;j++){
        int d=(i-j+22)%11;red[i][j]=(d<=2 || d>=9);
        if(i<11&&j<11&&!red[i][j])blue[i]|=1<<j;
    }
    a=9;run(start+chrono::seconds(100));
    if(!found){a=10;run(start+chrono::seconds(267));}
}
"""

def audit(word, a):
    w = tuple(int(c,16) for c in word)
    n = len(w)
    r = [[(x-y)%11 in (0,1,2,9,10) for y in w] for x in w]
    @lru_cache(None)
    def paths(i,j,size,low):
        if j-i+1<size or not r[i][j]:
            return 0
        if size==2:
            return 1
        return sum(paths(z,j,size-1,False) if low else paths(i,z,size-1,True)
                   for z in range(i+1,j))
    pairs = list(itertools.combinations(range(n),2))
    reds = tuple(sum(paths(i,j,a,low) for i,j in pairs) for low in (True,False))
    b = sum(not(r[i][j] or r[j][k] or r[k][l] or r[l][i])
            for i,j,k,l in itertools.combinations(range(n),4))
    print("AUDIT",word,"n",n,"blue edges",sum(not r[i][j] for i,j in pairs),
          "red low/high",reds,"blue perimeters",b,flush=True)
    return reds==(0,0) and b==0

assert audit("100110203334353655666679899898",10)
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td)/"weights")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    with subprocess.Popen([exe],text=True,stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("CANDIDATE "):
                _, a, w = line.split()
                assert len(w)==7*(int(a)-1)//2 and audit(w,int(a))
        assert p.wait()==0
```
