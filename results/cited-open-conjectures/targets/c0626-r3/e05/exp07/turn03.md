```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using W=uint32_t;
struct Word {W lo,hi; int len;};
vector<Word> words;
vector<int> ed;
int supp,orb,b[13],nw;
U allow_[13][2][35],level_[7][35];
int rp[24][9],sl[24],sr[24]; W ml[24],mr[24];
I lift[7][14],profiles[7],tested[7],excluded[7],peak[7][244],examples;
void prep(){
    for(int e=0;e<24;e++){
        int r=e/6,c=e%6,a=r<2?1:3,h=c<2?1:c<4?3:9;
        for(int p=0;p<9;p++) rp[e][p]=p+(((p/a%3+(r%2?2:1))%3)-p/a%3)*a;
        for(int k=0;k<27;k++){
            int t=(((k/h%3+(c%2?2:1))%3)-k/h%3)*h;
            if(t>0){ml[e]|=1u<<k;sl[e]=t;} else {mr[e]|=1u<<k;sr[e]=-t;}
        }
    }
    for(int d:{5,6})for(int z=0;z<=13;z++){
        I f[5]={1};
        for(int i=0;i<13;i++)for(int j=4;j>0;j--)
            f[j]+=f[j-1]+(i>=z && j>=2?f[j-2]:0);
        lift[d][z]=f[19-3*d];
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
    fill(&allow_[0][0][0],&allow_[0][0][0]+13*2*35,0);
    fill(level_[0],level_[0]+35,0);
    words.clear(); int n=0;
    for(int code=0;code<2187;code++){
        int z[13]{},q=code,s=0;
        for(int k=0;k<7;k++){s+=(z[fr[k]]=q%3);q/=3;}
        for(int i=0;i<6;i++){
            int t=0;for(int k=0;k<7;k++)t+=A[i][fr[k]]*z[fr[k]];
            s+=(z[piv[i]]=(3-t%3)%3);
        }
        assert(s%3==0);
        W lo=0,hi=0;
        for(int i=0;i<13;i++){if(z[i])lo|=1u<<i;if(z[i]==2)hi|=1u<<i;}
        words.push_back({lo,hi,(45-s)/3});
        if(s==15){
            int k=n/64; U bit=U(1)<<(n++%64);
            level_[0][k]|=bit;
            for(int i=0;i<13;i++) for(int v=z[i];v<=1;v++)allow_[i][v][k]|=bit;
        }
    }
    nw=(n+63)/64;
}
struct Lifts{
    int d, x[13];
    vector<W> masks;
    void enumerate(int i,int delta,W ban){
        if(i==13){
            if(delta)return;
            for(W m:masks)if(!(m&ban)){excluded[d]+=orb;return;}
            if(examples++<5){
                printf("nonexcluded support=%d orbit=%d x=",supp,orb);
                for(int v:x)printf("%d",v);puts("");
            }
            return;
        }
        for(int j=max(0,delta-2*(12-i));j<=min(delta,b[i]?2:1);j++){
            x[i]=3*b[i]+2-j;
            enumerate(i+1,delta-j,ban|(j?1u<<(13+i):0)|(j==2?1u<<i:0));
        }
    }
};
void screen(int d,int zeros){
    assert(d==5||d==6);
    profiles[d]+=orb;
    tested[d]+=orb*lift[d][zeros];
    int B=26-d,half=B/2,sz=0;
    W dp[11][9]{}; dp[0][0]=1;
    for(int i=0;i<13;i++){
        int e=ed[i];
        for(int j=0;j<b[i];j++){
            sz++;
            for(int l=min(sz,half);l>=1;l--)for(int p=0;p<9;p++){
                W v=dp[l-1][p];
                dp[l][rp[e][p]]|=((v&ml[e])<<sl[e])|((v&mr[e])>>sr[e]);
            }
        }
    }
    bool full[16]{};int ma=0;
    for(int l=7;l<=15;l++){
        int n=0;for(W v:dp[min(l,B-l)])n+=__builtin_popcount(v);
        full[l]=n==243; ma=max(ma,n);
    }
    peak[d][ma]+=orb;
    if(ma<243)return;
    Lifts a; a.d=d;
    for(auto w:words)if(full[w.len])a.masks.push_back(w.lo|(w.hi<<13));
    a.enumerate(0,19-3*d,0);
}
void floors(int d,int lo,int z,bool hit){
    if(!hit)screen(d,z);
    if(d==6)return;
    for(int i=lo;i<13;i++)if(b[i]){
        --b[i];bool next=false;
        if(hit)for(int k=0;k<nw;k++){
            U t=level_[d][k]&allow_[i][b[i]][k];
            level_[d+1][k]=t;next|=t!=0;
        }
        floors(d+1,i,z+(!b[i]),next);++b[i];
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
    vector<char> seen(1<<24);int reps=0;I supports=0;
    for(supp=0;supp<(1<<24);supp++){
        if(seen[supp]||__builtin_popcount((unsigned)supp)!=13)continue;
        ed.clear();for(int i=0;i<24;i++)if(supp>>i&1)ed.push_back(i);
        orb=0;for(auto&p:group){int m=0;for(int e:ed)m|=p[e];if(!seen[m]){seen[m]=1;orb++;}}
        int par[10];iota(par,par+10,0);
        auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
        for(int e:ed)par[root(e/6)]=root(4+e%6);
        bool conn=true;for(int i=1;i<10;i++)if(root(i)!=root(0))conn=false;
        if(!conn)continue;
        reps++;supports+=orb;kernel();fill(b,b+13,2);floors(0,0,0,nw!=0);
    }
    printf("support orbits %d labelled %lld\n",reps,(long long)supports);
    for(int d:{5,6}){
        printf("B=%d input floors %lld input tables %lld full-slice exclusions %lld remain %lld\n",
            26-d,(long long)profiles[d],(long long)tested[d],(long long)excluded[d],(long long)(tested[d]-excluded[d]));
        printf("peak sizes:");
        for(int n=0;n<=243;n++)if(peak[d][n])printf(" %d:%lld",n,(long long)peak[d][n]);
        puts("");
    }
    assert(tested[5]==722575392 && tested[6]==806687232);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,timeout=277,check=True)
```
