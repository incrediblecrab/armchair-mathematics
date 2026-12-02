```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Byte=unsigned char;
using Rows=array<Byte,30>;
using Word=array<int,30>;
const int W[]={5,6,6,4,2,1,2,4};
const int group_[]={0,1,2,3,4,-1,3,4};
int blue[8],step_[8],full,ec[30],oc[30],pre[31];
vector<array<Byte,256>> wt;
vector<Byte> future;
vector<pair<int,int>> rect[8];
Word word_;
long long nodes,leaves;
double deadline;
bool stopped;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
bool adj(int a,int b){return (blue[a]>>b)&1;}

void paths(const Word& w,int i,int j,bool atHigh,int len,array<long long,31>& count){
    count[len]++;
    for(int k=i+1;k<j;k++){
        if(atHigh && adj(w[j],w[k]))paths(w,k,j,false,len+1,count);
        if(!atHigh && adj(w[i],w[k]))paths(w,i,k,true,len+1,count);
    }
}
int certificate(const Word& w){
    int mult[8]={};
    array<long long,31> hist{};
    for(int a:w)mult[a]++;
    if(!equal(mult,mult+8,W))abort();
    int tri=0;
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
        if(adj(w[i],w[j]))paths(w,i,j,true,2,hist);
        else for(int k=j+1;k<30;k++)tri+=!adj(w[i],w[k])&&!adj(w[j],w[k]);
    }
    int mx=30;while(mx>1&&!hist[mx])mx--;
    printf("word ");for(int a:w)printf("%d",a);
    printf(" red triangles %d maximum forward blue AP %d; AP counts from 2 through %d:",tri,mx,mx);
    for(int k=2;k<=mx;k++)printf(" %lld",hist[k]);puts("");fflush(stdout);
    return mx;
}

void dfs(int j,int m,const Rows& r,int cash,int root);
struct UndoColumn {
    int j,u,a,root,lowR[30],lowC[30];
    Rows v;
    void scan(int i,int c,int cash){
        if(stopped)return;
        if(i<0){
            if(c)return;
            int rb=min(ec[j],29-j);
            for(int x=rb;x>=max(lowR[j],ec[j]-cash);x--){
                v[j]=x;
                dfs(j+1,u,v,cash-(ec[j]-x),root);
                if(stopped)return;
            }
            return;
        }
        // Column j, restricted to rows 0..i.
        if(c<lowC[i] || c>i+1 || c>wt[pre[i+1]][blue[a]]+cash)return;
        int x=v[i],lo=lowR[i],hi=min(ec[i],29-j);
        if(!adj(word_[i],a)){
            if(lo<=x&&x<=hi)scan(i-1,c,cash);
        }else if(c==x+1){
            if(lo<=x&&x<=hi){
                for(int old=x;old>=max(0,x-cash);old--)
                    scan(i-1,old,cash-(x-old));
            }
        }else if(c==x && c>0){
            for(int old=min(x-1,hi);old>=max(lo,x-1-cash);old--){
                v[i]=old;
                scan(i-1,c,cash-(x-1-old));
            }
            v[i]=x;
        }
    }
};
// Independent of the previous reverse-row search: reveal the word
// left-to-right, undoing whole columns in increasing vertex order.
void dfs(int j,int m,const Rows& r,int cash,int root){
    if(stopped)return;
    if((++nodes&8191)==0 && now()>deadline){stopped=true;return;}
    if(j==30){
        leaves++;
        if(certificate(word_)<=12)exit(0);
        abort();
    }
    int need=future[m];
    for(int i=0;i<j && need<=cash;i++)
        need+=max(0,r[i]-wt[m][blue[word_[i]]]);
    if(need>cash)return;
    for(int a=0;a<8;a++)if((j||a==root)&&wt[m][1<<a]){
        int u=m-step_[a];
        if(future[u]>cash)continue;
        pre[j+1]=full-u;word_[j]=a;
        UndoColumn S;S.j=j;S.u=u;S.a=a;S.root=root;S.v=r;
        bool ok=true;
        for(int i=0;i<=j;i++){
            // Guaranteed EVEN rank at row i from a blue rectangle:
            // h compatible earlier lows before i and h unplaced highs.
            int lb=0;
            for(auto [side,opp]:rect[word_[i]])
                lb=max(lb,(int)min(wt[pre[i]][side],wt[u][opp]));
            S.lowR[i]=lb;
            if(lb>(i==j?ec[j]:r[i])){ok=false;break;}
            if(i==j)break;
            // Guaranteed ODD rank at column j from h known lows and h
            // highs among j..29, including j as the last selected high.
            lb=0;
            for(auto [side,opp]:rect[a])
                lb=max(lb,(int)min(wt[pre[i+1]][opp],wt[m][side]));
            S.lowC[i]=lb;
        }
        if(ok)for(int c=oc[j];c>=max(0,oc[j]-cash);c--)
            S.scan(j-1,c,cash-(oc[j]-c));
        if(stopped)return;
    }
}

double energy(const Word& w){
    // Generating function for all blue forward APs, weighted by 64^edges.
    double col[30]={},total=0;
    for(int i=0;i<30;i++){
        double row=0;
        for(int j=29;j>i;j--)if(adj(w[i],w[j])){
            double o=64*(1+row),e=64*col[j];
            row+=e;col[j]+=o;total+=o+e;
        }
    }
    return log(total)/log(64.);
}
void seek(double seconds){
    mt19937 gen(31330);
    uniform_real_distribution<double> U(0,1);
    Word base{},best{},v{};
    int idx=0;
    for(int a=0;a<8;a++)for(int k=0;k<W[a];k++)base[idx++]=a;
    double be=1e100,end=now()+seconds;
    int rounds=0;
    while(now()<end){
        if(rounds%4==0){v=base;shuffle(v.begin(),v.end(),gen);}
        else{
            v=best;
            for(int k=0;k<1+rounds%9;k++)swap(v[gen()%30],v[gen()%30]);
        }
        double en=energy(v);
        for(int k=0;k<8000;k++){
            int i=gen()%30,j=gen()%30;if(i==j)continue;
            Word n=v;
            if(gen()%3==0)swap(n[i],n[j]);
            else if(i<j)rotate(n.begin()+i,n.begin()+i+1,n.begin()+j+1);
            else rotate(n.begin()+j,n.begin()+i,n.begin()+i+1);
            if(n==v)continue;
            double e=energy(n),t=.19*exp(-4.*k/8000);
            if(e<en || U(gen)<exp((en-e)/t)){v=n;en=e;}
            if(e<be){
                be=e;best=n;
                // Fewer than 64^13 weighted units guarantees no 13-edge path.
                if(be<13){printf("Exact recount of optimization witness: ");certificate(best);return;}
            }
        }
        rounds++;
    }
    printf("Best order after %d optimization rounds: ",rounds);certificate(best);
}

int main(){
    int n=1;
    for(int a=0;a<8;a++){
        step_[a]=n;n*=W[a]+1;
        for(int b=0;b<8;b++){
            bool red;
            if(a==5||b==5){
                int z=a==5?b:a;red=z==1||z==4||z==6;
            }else{
                int d=abs(group_[a]-group_[b]);
                red=(d==1||d==4)&&!((a==4&&b==6)||(a==6&&b==4));
            }
            if(!red)blue[a]|=1<<b;
        }
    }
    int common[256];common[0]=255;
    for(int t=1;t<256;t++)common[t]=common[t&(t-1)]&blue[__builtin_ctz(t)];
    for(int t=1;t<256;t++)if(common[t]&&common[common[t]]==t)
        for(int a=0;a<8;a++)if(t>>a&1)rect[a].push_back({t,common[t]});
    full=n-1;wt.resize(n);future.resize(n);
    for(int m=0;m<n;m++){
        int counts[8];
        for(int a=0;a<8;a++)counts[a]=m/step_[a]%(W[a]+1);
        for(int s=1;s<256;s++)
            wt[m][s]=wt[m][s&(s-1)]+counts[__builtin_ctz(s)];
    }
    int cap=0;
    for(int i=0;i<30;i++){
        ec[i]=min({5,i,29-i});oc[i]=min({6,i,30-i});cap+=ec[i]+oc[i];
    }
    int edges=0;
    for(int a=0;a<8;a++)edges+=W[a]*(wt[full][blue[a]]-1);
    printf("capacity %d blue edges %d budget %d\n",cap,edges/2,cap-edges/2);
    if(cap!=264||edges!=522)abort();
    for(int m=1;m<n;m++){
        int j=30-wt[m][255],ans=100;
        for(int a=0;a<8;a++)if(wt[m][1<<a]){
            int u=m-step_[a];
            ans=min(ans,future[u]+max(0,ec[j]-wt[u][blue[a]])
                                  +max(0,oc[j]-wt[full-m][blue[a]]));
        }
        future[m]=ans;
    }
    double start=now();
    for(int a=0;a<8;a++){
        nodes=leaves=0;stopped=false;deadline=now()+24;
        dfs(0,full,Rows{},3,a);
        printf("column-undo FIRST %d %s nodes %lld leaves %lld\n",
               a,stopped?"PARTIAL":"EXHAUSTED",nodes,leaves);fflush(stdout);
    }
    seek(min(65.,max(25.,245.-(now()-start))));
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / 'crosscheck.cpp').write_text(src)
    cc = shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    subprocess.run([cc, '-O3', '-std=c++17', str(p / 'crosscheck.cpp'),
                    '-o', str(p / 'crosscheck')], check=True)
    subprocess.run([str(p / 'crosscheck')], check=True, timeout=275)
```
