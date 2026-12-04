```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess

# Scan complete columns from left to right, inverting the true inward-path
# recurrence in each row. The total budget for skipped counter levels and
# unfilled final levels is exactly e(red)-210.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
const int W[5][8]={
 {1,1,1,6,6,6,6,6},{1,1,2,5,6,6,6,6},{1,1,3,4,6,6,6,6},
 {1,2,2,5,5,6,6,6},{1,2,3,4,5,6,6,6}};
const int R[5][8]={
 {164,84,11,196,162,81,42,25},{138,69,50,49,140,76,162,81},
 {138,69,50,49,140,76,162,81},{134,81,41,84,42,148,138,97},
 {134,73,49,50,76,140,146,97}};
int g,remn[8],word[33],rowv[33],cc[33],rc[33],blue[8],lo[34][33];
int room,secs;
vector<pair<int,int>> bic;
uint64_t nodes,cells,cutlb,cutfuture,levels[34];
bool timed,found;
Clock::time_point start;

void searchcol(int j,int slack);

void cell(int j,int i,int b,int slack,int tag,const int *tail){
    if(timed||found) return;
    ++cells;
    // At most one column increment per remaining blue cell, apart from
    // extra levels, which themselves cost slack.
    if(b>cc[j] || cc[j]-b>tail[i]+slack) return;
    if(i==j){
        slack-=cc[j]-b;
        if(slack<0) return;
        for(int d=min(rc[j],slack);d>=0;--d){
            rowv[j]=rc[j]-d;
            if(rowv[j]>=lo[j+1][j]) searchcol(j+1,slack-d);
        }
        return;
    }
    if(!(blue[tag]>>word[i]&1)){
        cell(j,i+1,b,slack,tag,tail);
        return;
    }
    int a=rowv[i],floor=lo[j+1][i];
    // Incoming column b; outgoing row a (known from its left side).
    // If the column grew: incoming row a, outgoing column a+1.
    // If the row grew: necessarily a=b; incoming row u<b.
    if(a<b || a<floor) return;
    if(a<cc[j] && a-b<=slack)
        cell(j,i+1,a+1,slack-(a-b),tag,tail);
    if(a==b){
        int last=max(floor,b-1-slack);
        for(int u=b-1;u>=last;--u){
            rowv[i]=u;
            cell(j,i+1,b,slack-(b-u-1),tag,tail);
        }
        rowv[i]=a;
    }
}

void searchcol(int j,int slack){
    if(timed||found) return;
    ++levels[j];
    if((++nodes&65535)==0 &&
       chrono::duration<double>(Clock::now()-start).count()>secs){
        timed=true;return;
    }
    if(j==33){
        for(int i=0;i<33;++i) if(rowv[i]) return;
        if(slack) return;
        found=true;
        printf("WITNESS graph %d word ",g+1);
        for(int v:word)printf("%d",v);
        puts(""); fflush(stdout);
        return;
    }
    int nblue[8]={};
    for(int t=0;t<8;++t)for(int v=0;v<8;++v)
        if(blue[t]>>v&1)nblue[t]+=remn[v];
    int shortfall=0;
    for(int i=0;i<j;++i){
        if(rowv[i]>33-j || (shortfall+=max(0,rowv[i]-nblue[word[i]]))>slack){
            ++cutfuture;return;
        }
    }
    // A row may spend at most rowv[i] future blue cells. In any future
    // column blue at i, all column increments from preceding rows must
    // fit below rowv[i]. Check this simultaneously for all future columns.
    int ncompat[8]={},futurecap[8],last[34][8];
    fill(futurecap,futurecap+8,6);
    for(int i=j-1;i>=0;--i)for(int t=0;t<8;++t){
        last[i][t]=futurecap[t];
        if(blue[t]>>word[i]&1)futurecap[t]=min(futurecap[t],rowv[i]);
    }
    int available=0,cellcount=0,pertype[8]={};
    for(int i=0;i<j;++i){
        available+=rowv[i]; cellcount+=nblue[word[i]];
        int bound=available;
        for(int t=0;t<8;++t){
            if(blue[t]>>word[i]&1)
                pertype[t]=min(pertype[t],rowv[i])+1;
            bound+=remn[t]*min(pertype[t],last[i][t]);
        }
        if(cellcount>bound){++cutfuture;return;}
    }
    for(int tag=0;tag<8;++tag)if(remn[tag]){
        word[j]=tag; --remn[tag];
        int *floor=lo[j+1];
        fill(floor,floor+j+1,0);
        bool fail=false;
        // A complete blue rectangle with d earlier rows and d remaining
        // columns gives a traversal of 2d edges ending at this left vertex.
        for(auto uv:bic){
            int U=uv.first,V=uv.second,m=0,h=0;
            for(int t=0;t<8;++t)if(V>>t&1)m+=remn[t];
            if(!m)continue;
            for(int i=0;i<=j;++i)if(U>>word[i]&1){
                floor[i]=max(floor[i],min(h,m)); ++h;
                if(floor[i]>(i==j?rc[j]:rowv[i])){fail=true;break;}
            }
            if(fail)break;
        }
        if(fail)++cutlb;
        else{
            int tail[34];tail[j]=0;
            for(int i=j-1;i>=0;--i)tail[i]=tail[i+1]+((blue[tag]>>word[i])&1);
            cell(j,0,0,slack,tag,tail);
        }
        ++remn[tag];
        if(timed||found)return;
    }
}

int main(int argc,char**argv){
    secs=argc>1?atoi(argv[1]):40;
    for(g=4;g>=0;--g){
        int twice=0;
        for(int t=0;t<8;++t){
            blue[t]=255^R[g][t]; remn[t]=W[g][t];
            for(int v=0;v<8;++v)if(R[g][t]>>v&1)twice+=W[g][t]*W[g][v];
        }
        room=twice/2-210;
        for(int i=0;i<33;++i){
            cc[i]=min({6,i,33-i}); rc[i]=min({6,i,32-i});
        }
        bic.clear();
        for(int U=1;U<256;++U){
            int V=255;
            for(int t=0;t<8;++t)if(U>>t&1)V&=blue[t];
            if(!V)continue;
            int UU=255;
            for(int t=0;t<8;++t)if(V>>t&1)UU&=blue[t];
            if(U==UU)bic.push_back({U,V});
        }
        start=Clock::now();timed=found=false;nodes=cells=cutlb=cutfuture=0;
        fill(levels,levels+34,0);
        searchcol(0,room);
        printf("graph %d slack %d %s nodes %llu cells %llu biclique-prunes %llu future-prunes %llu seconds %.3f\n",
               g+1,room,found?"SAT":timed?"PARTIAL":"EXHAUSTED",
               (unsigned long long)nodes,(unsigned long long)cells,(unsigned long long)cutlb,
               (unsigned long long)cutfuture,chrono::duration<double>(Clock::now()-start).count());
        printf("nodes by placed columns:");for(auto n:levels)printf(" %llu",(unsigned long long)n);
        puts("");fflush(stdout);
        if(found)break;
    }
}
'''
compiler = which("c++") or which("g++") or which("clang++")
assert compiler, "C++ compiler unavailable"
with TemporaryDirectory(prefix="pentagon-rank-inversion-") as tmp:
    path = Path(tmp)
    (path/"inv.cpp").write_text(src)
    subprocess.run([compiler,"-std=c++17","-O3","-o",str(path/"inv"),str(path/"inv.cpp")],check=True)
    subprocess.run([str(path/"inv"),"43"],check=True,timeout=265)
```
