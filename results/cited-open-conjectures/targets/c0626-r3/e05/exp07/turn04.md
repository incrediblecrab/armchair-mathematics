```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using L=long long;
vector<int> ed;
int supp,orb,b[13],nw;
U allow_[13][2][35],level_[7][35];
int rp[24][9],sl[24],sr[24]; W ml[24],mr[24];
int sub[243][243],neg[243],ge[24];
struct Pair {int l,k,target,nonzero;};
vector<Pair> pairs_;
L input,hard,pass,fail,examples,peakdist[244],covered[14],hardrep;
int add(int a,int b){
    int ans=0;
    for(int q=1;q<=81;q*=3){ans+=q*((a/q%3+b/q%3)%3);}
    return ans;
}
void prep(){
    for(int x=0;x<243;x++)neg[x]=add(x,x);
    for(int x=0;x<243;x++)for(int y=0;y<243;y++)sub[x][y]=add(x,neg[y]);
    for(int e=0;e<24;e++){
        int r=e/6,c=e%6,a=r<2?1:3,h=c<2?1:c<4?3:9;
        ge[e]=a*(1+r%2)+9*h*(1+c%2);
        for(int p=0;p<9;p++) rp[e][p]=p+(((p/a%3+(r%2?2:1))%3)-p/a%3)*a;
        for(int k=0;k<27;k++){
            int t=(((k/h%3+(c%2?2:1))%3)-k/h%3)*h;
            if(t>0){ml[e]|=1u<<k;sl[e]=t;} else {mr[e]|=1u<<k;sr[e]=-t;}
        }
    }
}
void kernel(){
    int A[6][13]{},piv[6],fr[7],rank=0,nf=0;
    for(int i=0;i<13;i++){
        int e=ed[i],r=e/6,c=e%6;
        A[0][i]=1; A[1+r/2][i]=1+r%2; A[3+c/2][i]=1+c%2;
    }
    for(int j=0;j<13;j++){
        int h=rank;
        while(h<6&&!A[h][j])h++;
        if(h==6){assert(nf<7);fr[nf++]=j;continue;}
        swap(A[h],A[rank]); int inv=A[rank][j];
        for(int&v:A[rank])v=v*inv%3;
        for(int i=0;i<6;i++)if(i!=rank){
            int t=3-A[i][j];
            for(int k=0;k<13;k++)A[i][k]=(A[i][k]+t*A[rank][k])%3;
        }
        piv[rank++]=j;
    }
    assert(nf==7&&rank==6);
    memset(allow_,0,sizeof allow_);memset(level_[0],0,sizeof level_[0]);
    pairs_.clear(); int n=0;
    for(int code=0;code<2187;code++){
        int z[13]{},q=code,s=0;
        for(int k=0;k<7;k++){s+=(z[fr[k]]=q%3);q/=3;}
        for(int i=0;i<6;i++){
            int t=0;for(int k=0;k<7;k++)t+=A[i][fr[k]]*z[fr[k]];
            s+=(z[piv[i]]=(3-t%3)%3);
        }
        assert(s%3==0);
        if(code){
            int first=0;while(!z[first])first++;
            if(z[first]==1){
                int mask=0,g=0;
                for(int i=0;i<13;i++)if(z[i]){
                    mask|=1<<i;g=sub[g][ge[ed[i]]];
                }
                int minus_s=3*__builtin_popcount((unsigned)mask)-s;
                pairs_.push_back({(45-s)/3,(45-minus_s)/3,g,mask});
            }
        }
        if(s==15){
            int k=n/64; U bit=U(1)<<(n++%64);
            level_[0][k]|=bit;
            for(int i=0;i<13;i++)for(int v=z[i];v<=1;v++)allow_[i][v][k]|=bit;
        }
    }
    assert(pairs_.size()==1093);
    nw=(n+63)/64;
}
void screen(){
    input+=orb;
    W dp[11][9]{}; dp[0][0]=1;
    int sz=0,total=0;
    for(int i=0;i<13;i++){
        int e=ed[i];
        for(int j=0;j<b[i];j++){
            sz++;total=add(total,ge[e]);
            for(int l=min(sz,10);l>=1;l--)for(int p=0;p<9;p++){
                W v=dp[l-1][p];
                dp[l][rp[e][p]]|=((v&ml[e])<<sl[e])|((v&mr[e])>>sr[e]);
            }
        }
    }
    assert(sz==20);
    int peak=0;
    for(int l=7;l<=15;l++){
        int n=0;for(W v:dp[min(l,20-l)])n+=__builtin_popcount(v);
        peak=max(peak,n);
    }
    peakdist[peak]+=orb;
    if(peak==243)return;
    ++hardrep;hard+=orb;
    // R_l = all length-l sums in the ternary sequence with capacities b.
    // If both lifted selections t+3z and (-t mod 3)+3z' fail, their
    // target z-sums are holes at the two lengths. Those targets must add
    // to -sum_{t_i!=0} g_i, independent of every high digit.
    bool hole[16][243]{};
    for(int l=7;l<=15;l++)for(int g=0;g<243;g++){
        int h=l<=10?g:sub[total][g];
        hole[l][g]=!(dp[min(l,20-l)][h%9]>>(h/9)&1);
    }
    int solved=0;
    for(auto p:pairs_){
        int usable=(~p.nonzero)&8191&~solved;
        if(!usable)continue;
        bool possible=false;
        for(int h=0;h<243;h++)if(hole[p.l][h] && hole[p.k][sub[p.target][h]]){
            possible=true;break;
        }
        if(!possible)solved|=usable;
        if(solved==8191)break;
    }
    int n=__builtin_popcount((unsigned)solved);
    covered[n]+=orb;pass+=n*orb;fail+=(13-n)*orb;
    if(n!=13 && examples++<10){
        printf("unsolved supp=%d b=",supp);for(int v:b)printf("%d",v);
        printf(" unsolved positions mask=%d orbit=%d\n",8191^solved,orb);
    }
}
void floors(int d,int lo,bool hit){
    if(d==6){if(!hit)screen();return;}
    for(int i=lo;i<13;i++)if(b[i]){
        --b[i];bool next=false;
        if(hit)for(int k=0;k<nw;k++){
            U t=level_[d][k]&allow_[i][b[i]][k];
            level_[d+1][k]=t;next|=t!=0;
        }
        floors(d+1,i,next);++b[i];
    }
}
vector<vector<int>> perms(int n){
    vector<int> p(n);iota(p.begin(),p.end(),0);vector<vector<int>> R;
    do{
        bool ok=true;for(int i=0;i<n;i+=2)if((p[i]^1)!=p[i+1])ok=false;
        if(ok)R.push_back(p);
    }while(next_permutation(p.begin(),p.end()));return R;
}
int main(){
    prep();vector<array<int,24>> group;
    for(auto r:perms(4))for(auto c:perms(6)){
        array<int,24> p;for(int i=0;i<24;i++)p[i]=1<<(6*r[i/6]+c[i%6]);group.push_back(p);
    }
    vector<char> seen(1<<24);int reps=0;L supports=0;
    for(supp=0;supp<(1<<24);supp++){
        if(seen[supp]||__builtin_popcount((unsigned)supp)!=13)continue;
        ed.clear();for(int i=0;i<24;i++)if(supp>>i&1)ed.push_back(i);
        orb=0;for(auto&p:group){int m=0;for(int e:ed)m|=p[e];if(!seen[m]){seen[m]=1;orb++;}}
        int par[10];iota(par,par+10,0);
        auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
        for(int e:ed)par[root(e/6)]=root(4+e%6);
        bool conn=true;for(int i=1;i<10;i++)if(root(i)!=root(0))conn=false;
        if(!conn)continue;
        reps++;supports+=orb;kernel();fill(b,b+13,2);floors(0,0,nw!=0);
    }
    printf("support orbits %d labelled %lld; B=20 initial missing floors %lld\n",reps,supports,input);
    for(int n=0;n<=243;n++)if(peakdist[n])printf("peak %d labelled floors %lld\n",n,peakdist[n]);
    printf("peak-deficient profiles over orbit representatives %lld, labelled %lld\n",hardrep,hard);
    for(int n=0;n<=13;n++)if(covered[n])printf("holes certified %d/13: %lld labelled floors\n",n,covered[n]);
    printf("remaining tables %lld -> %lld excluded by opposite residues, %lld unresolved\n",13*hard,pass,fail);
    assert(input==62052864 && hard==349056 && 13*hard==4537728);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,timeout=277,check=True)
```
