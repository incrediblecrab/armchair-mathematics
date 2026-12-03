```python
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;

constexpr int N=390625, ALL=N-1;
int pw[8]={1,5,25,125,625,3125,15625,78125};
bool red[8][8], tr[N][8], cutok[N];
unsigned char cnt[N][8], F[N][8], H[N][8], sz[N];
int lb[N], Q[N], cost[N][8], fw[N], bw[N];

void lattice(){
    vector<pair<int,int>> bic;
    for(int m=1;m<256;m++){
        int n=255;
        for(int x=0;x<8;x++) if(m>>x&1)
            for(int y=0;y<8;y++) if(!red[x][y]) n &= ~(1<<y);
        if(!n) continue;
        int mm=255;
        for(int y=0;y<8;y++) if(n>>y&1)
            for(int x=0;x<8;x++) if(!red[x][y]) mm &= ~(1<<x);
        if(m==mm) bic.emplace_back(m,n);
    }
    for(int s=0;s<N;s++){
        int k=0, twice=0, cap=0;
        for(int x=0;x<8;x++){
            cnt[s][x]=s/pw[x]%5; k+=cnt[s][x];
            F[s][x]=s?99:1; H[s][x]=1;
        }
        sz[s]=k;
        Q[s]=s?1000:0;
        for(int y=0;y<8;y++) if(cnt[s][y]){
            int p=s-pw[y];
            Q[s]=min(Q[s],Q[p]+F[p][y]-1);
            for(int x=0;x<8;x++){
                int f=F[p][x];
                if(red[x][y]){
                    f=max(f,1+F[p][y]);
                    H[s][x]=max<int>(H[s][x],1+H[p][y]);
                    twice+=cnt[s][x]*cnt[s][y];
                }
                F[s][x]=min<int>(F[s][x],f);
            }
        }
        for(int i=0;i<k;i++) cap+=min(i,12);
        lb[s]=max(0,cap+Q[s]-(twice-k));
        cutok[s]=true;
        for(auto ab:bic){
            int a=0,b=0;
            for(int x=0;x<8;x++){
                if(ab.first>>x&1) a+=cnt[s][x];
                if(ab.second>>x&1) b+=4-cnt[s][x];
            }
            if(a>=7&&b>=7){cutok[s]=false;break;}
        }
    }
    for(int s=0;s<N;s++) if(lb[s]+lb[ALL-s]>4) cutok[s]=false;
    fill(fw,fw+N,1000); fill(bw,bw+N,1000); fw[0]=bw[ALL]=0;
    for(int s=0;s<N;s++) if(cutok[s]){
        for(int x=0;x<8;x++) if(cnt[s][x]<4){
            int p=s+pw[x], r=ALL-p;
            if(!cutok[p]||F[s][x]>13||F[r][x]>13) continue;
            tr[s][x]=true;
            cost[s][x]=max(0,min(13,1+sz[s])-H[s][x])
                      +max(0,min(13,1+sz[r])-H[r][x]);
            fw[p]=min(fw[p],fw[s]+cost[s][x]);
        }
    }
    for(int s=ALL-1;s>=0;s--) for(int x=0;x<8;x++) if(tr[s][x])
        bw[s]=min(bw[s],bw[s+pw[x]]+cost[s][x]);
    int tot=0;
    for(int s=0;s<N;s++) for(int x=0;x<8;x++) if(tr[s][x]){
        tr[s][x]=(fw[s]+cost[s][x]+bw[s+pw[x]]<=4);
        tot+=tr[s][x];
    }
    printf("count-lattice transitions (before first-label normalization): %d\n",tot);
}

vector<string> words;
void gen(string &s,int a,int b,int c){
    if(a+b+c){
        if(a){s.push_back('0');gen(s,a-1,b,c);s.pop_back();}
        if(b){s.push_back('1');gen(s,a,b-1,c);s.pop_back();}
        if(c){s.push_back('2');gen(s,a,b,c-1);s.pop_back();}
        return;
    }
    int L[16],R[16]; fill(L,L+16,1);fill(R,R+16,1);
    for(int j=1;j<16;j++){
        int z=1;
        for(int i=j-1;i>=0;i--) if(s[i]+s[j]!=2*'0'+3){
            int r=R[i]; R[i]=max(r,z+1);z=max(z,r+1);
            if(R[i]>13||z>13) return;
        }
        L[j]=z;
    }
    words.push_back(s);
}

struct Node{
    int next[3]={-1,-1,-1}, lo=-1, hi=0, quick=-1;
    vector<uint16_t> rev;
};
vector<Node> trie(1);
vector<unsigned char> quick;
int nq=0, diamonds=0;
vector<pair<int,int>> member[8];

bool rawcompat(int a,int b){
    if(trie[a].rev.size()>trie[b].rev.size()) swap(a,b);
    auto &v=trie[a].rev;
    auto it=lower_bound(v.begin(),v.end(),trie[b].lo);
    return it!=v.end() && *it<trie[b].hi;
}
bool compat(int a,int b){
    int i=trie[a].quick,j=trie[b].quick;
    return (i>=0 && j>=0)?quick[i*nq+j]:rawcompat(a,b);
}
void projections(){
    string w;gen(w,8,4,4);
    if(words.size()!=39026) abort();
    trie[0].quick=nq++;
    for(int k=0;k<(int)words.size();k++){
        string t=words[k];reverse(t.begin(),t.end());
        int rev=lower_bound(words.begin(),words.end(),t)-words.begin();
        if(rev==(int)words.size()||words[rev]!=t) abort();
        int n=0;
        for(int d=0;;d++){
            if(trie[n].lo<0)trie[n].lo=k;
            trie[n].hi=k+1; trie[n].rev.push_back(rev);
            if(d==16)break;
            int c=words[k][d]-'0', p=trie[n].next[c];
            if(p<0){
                p=trie.size(); trie[n].next[c]=p; trie.emplace_back();
                if(d+1<=6)trie[p].quick=nq++;
            }
            n=p;
        }
    }
    vector<int> sm(nq);
    for(int n=0;n<(int)trie.size();n++){
        sort(trie[n].rev.begin(),trie[n].rev.end());
        if(trie[n].quick>=0)sm[trie[n].quick]=n;
    }
    quick.resize(nq*nq);
    for(int i=0;i<nq;i++)for(int j=0;j<nq;j++)
        quick[i*nq+j]=rawcompat(sm[i],sm[j]);
    for(int m=0;m<256;m++) if(__builtin_popcount((unsigned)m)==4){
        int a=-1,b=-1,miss=0;
        for(int i=0;i<8;i++)if(m>>i&1)
            for(int j=i+1;j<8;j++)if((m>>j&1)&&!red[i][j]){
                a=i;b=j;miss++;
            }
        if(miss==1){
            for(int i=0;i<8;i++)if(m>>i&1)
                member[i].emplace_back(diamonds,i==a?1:i==b?2:0);
            diamonds++;
        }
    }
    if(diamonds!=8)abort();
    printf("exact diamond domain %zu, trie nodes %zu\n",words.size(),trie.size());
}

struct Side{
    int n=0, idx=0, loss=0, proj[8]={}, prefix[16]={};
    unsigned char w[16]={}, rank[16]={}, cap[16]={};
};
struct State{Side side[2];int corner=0;};
uint64_t nodes[33]={}, leaves=0, total=0;
int maxdepth=0, shard=-1;
chrono::steady_clock::time_point start;
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}

bool extend(State &st,int h,int x){
    Side &s=st.side[h], &o=st.side[1-h];
    int n=s.n;
    if(!tr[s.idx][x] || cnt[s.idx][x]+cnt[o.idx][x]==4)return false;
    int z=1;
    for(int i=n-1;i>=0;i--) if(red[x][s.w[i]]){
        int b=s.rank[i]; s.loss+=max(0,abs(z-b)-1);
        s.rank[i]=max(b,z+1); z=max(z,b+1);
        if(s.rank[i]>13||z>13)return false;
    }
    s.loss+=min(13,n+1)-z;
    if(st.side[0].loss>2||s.loss+o.loss+st.corner>4)return false;
    s.rank[n]=1;s.w[n]=x;s.n++;s.idx+=pw[x];s.prefix[n]=s.idx;

    // Move the corner interface inwards through this red/blue row.
    int row=13;
    for(int i=0;i<o.n;i++) if(red[x][o.w[i]]){
        int col=o.cap[i];st.corner+=max(0,abs(col-row)-1);
        o.cap[i]=min(col,row-1);row=min(row,col-1);
        if(row<1||o.cap[i]<1)return false;
    }
    s.cap[n]=row;
    if(s.loss+o.loss+st.corner>4)return false;
    int slack=0;
    for(int u=0;u<2;u++){
        const Side &a=st.side[u],&b=st.side[1-u];
        for(int i=0;i<a.n;i++){
            int p=ALL-b.idx-a.prefix[i],v=a.w[i],cap=a.cap[i];
            if(a.rank[i]>cap||F[p][v]>cap)return false;
            // Each unused unit of interface cap ultimately consumes budget.
            slack+=max(0,cap-H[p][v]);
        }
    }
    if(s.loss+o.loss+st.corner+slack>4)return false;
    for(auto kv:member[x]){
        int k=kv.first,v=kv.second,p=trie[s.proj[k]].next[v];
        if(p<0||!compat(p,o.proj[k]))return false;
        s.proj[k]=p;
    }
    return true;
}

void certify(const State &st){
    int w[32],A[32][32]={},B[32][32]={},hi=0,lo=0,tri=0,edges=0;
    for(int i=0;i<16;i++){w[i]=st.side[0].w[i];w[31-i]=st.side[1].w[i];}
    for(int d=0;d<32;d++)for(int i=0,j=d;j<32;i++,j++){
        A[i][j]=B[i][j]=1;
        for(int k=i;k<j;k++)if(red[w[k]][w[j]])
            A[i][j]=max(A[i][j],1+B[k][j-1]);
        for(int k=i+1;k<=j;k++)if(red[w[i]][w[k]])
            B[i][j]=max(B[i][j],1+A[i+1][k]);
        hi=max(hi,A[i][j]);lo=max(lo,B[i][j]);
    }
    for(int i=0;i<32;i++)for(int j=i+1;j<32;j++){
        edges+=red[w[i]][w[j]];
        for(int k=j+1;k<32;k++)
            tri+=!(red[w[i]][w[j]]||red[w[i]][w[k]]||red[w[j]][w[k]]);
    }
    if(hi<=13&&lo<=13){
        if(tri||edges!=304)abort();
        printf("WITNESS ");for(int x:w)printf("%d",x);
        printf(" high=%d low=%d triangles=%d/4960 red=%d\n",hi,lo,tri,edges);
        exit(0);
    }
}
void dfs(const State &st,int dep,bool signfixed){
    nodes[dep]++;total++;maxdepth=max(maxdepth,dep);
    if((total&262143)==0 && elapsed()>255){
        printf("INCOMPLETE in last-label shard %d; nodes %llu maxdepth %d leaves %llu\n",
            shard,(unsigned long long)total,maxdepth,(unsigned long long)leaves);
        exit(0);
    }
    if(dep==32){leaves++;certify(st);return;}
    for(int x=0;x<(dep?8:1);x++){
        // Negate all labels if the first non-self-inverse label is 5,6,7.
        if(!signfixed && x>4)continue;
        int h=dep%2;
        if(!tr[st.side[h].idx][x])continue;
        State next=st;
        if(!extend(next,h,x))continue;
        if(dep==1)shard=x;
        uint64_t before=total;
        dfs(next,dep+1,signfixed||(x!=0&&x!=4));
        if(dep==1)printf("completed last-label shard %d: %llu nodes, time %.2fs\n",
                         x,(unsigned long long)(total-before),elapsed());
    }
}
int main(){
    setbuf(stdout,nullptr);start=chrono::steady_clock::now();
    for(int x=0;x<8;x++)for(int y=0;y<8;y++){
        int d=(x-y+8)%8;red[x][y]=d!=1&&d!=4&&d!=7;
    }
    lattice();projections();
    State root{};dfs(root,0,false);
    printf("UNSAT: this family excluded; nodes by depth:");
    for(auto n:nodes)printf(" %llu",(unsigned long long)n);
    printf("; leaves %llu; %.2fs\n",(unsigned long long)leaves,elapsed());
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "search.cpp").write_text(src)
    subprocess.run(["c++", "-O3", "-std=c++17", str(p / "search.cpp"),
                    "-o", str(p / "search")], check=True)
    subprocess.run([str(p / "search")], check=True, timeout=276)
```
