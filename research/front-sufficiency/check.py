"""Finite checks of the exact front-prefix mechanism; not a proof."""
def rule(a,b,c):
    return a ^ (b | c)

def rows(seed,N,L):
    r=bytearray(seed(i-L) for i in range(2*L+1))
    out=[r]
    for _ in range(N):
        q=bytearray(len(r))
        for i in range(1,len(r)-1):
            q[i]=rule(r[i-1],r[i],r[i+1])
        r=q
        out.append(r)
    return out

checks=0
for D in range(8):
    for rp in range(3):
        for t in range(9):
            seen=set()
            for mask in range(2**(D+1)):
                def seed(p):
                    if -D<=p<=0:
                        return (mask>>(-p))&1
                    if p>0:
                        return p%2 if rp==1 else int(p==3) if rp==2 else 0
                    return 0
                L=24
                rr=rows(seed,t,L)[t]
                word=sum(rr[L+t-d]<<d for d in range(D+1))
                if word in seen:
                    raise ValueError("front-prefix collision")
                seen.add(word)
                checks+=1

# A finite realization prefix is computed via the donor's independent
# left-permutive time-column recurrence, then tested by direct row evolution.
# Boundary truncations are outside every checked site's backward cone.
N=48
L=2*N+8
S=rows(lambda p:int(p==0),N,L)
counter=0
for D in range(17):
    c=[S[t][L] if t<=D else 0 for t in range(N+1)]
    rhs=bytearray(N+2)
    y=[]
    for t in range(N+1):
        y.append(rhs[1])
        q=bytearray(len(rhs))
        q[0]=c[t+1] if t<N else 0
        for p in range(1,len(rhs)-1):
            q[p]=rule(c[t] if p==1 else rhs[p-1],rhs[p],rhs[p+1])
        rhs=q
    lc=[c,[c[t+1]^(c[t]|y[t]) for t in range(N)]]
    for k in range(2,N+1):
        a,b=lc[k-1],lc[k-2]
        lc.append([a[t+1]^(a[t]|b[t]) for t in range(len(a)-1)])
    A=rows(lambda p:lc[-p][0] if -N<=p<=0 else 0,N,L)
    for t in range(N+1):
        if A[t][L]!=c[t]:
            raise ValueError("prescribed center")
        counter+=1
        for d in range(D+1):
            if A[t][L+t-d]!=S[t][L+t-d]:
                raise ValueError("front ray")
            counter+=1

if (checks,counter)!=(13770,8330):
    raise ValueError("control count")
print(checks,counter)
