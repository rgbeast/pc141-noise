"""Exact one-link and single-plaquette checks, independent of Lean."""
from fractions import Fraction as Q

def derivative(p, a):
    # e^(-au) d/du (p(u) e^(au))
    return [a*x + ((i+1)*p[i+1] if i+1<len(p) else 0) for i,x in enumerate(p)]

def advance(p,a,t):
    d = derivative(p,a)
    dd = derivative(d,a)
    q = p+[Q(0),Q(0)]
    for j in range(len(p)):
        q[j] -= t*dd[j]
        q[j+2] += t*dd[j]
        q[j+1] += 3*t*d[j]
    return q

def check(beta,faces,steps):
    # Six aligned incident faces, or one isolated plaquette.
    # For the latter all four link Laplacians act on the same real part.
    N = max(4,(beta+1)//2)
    t = Q(1,800*(2*N)**2)
    p = [Q(1)]
    for k in range(steps*N):
        q = advance(p,faces*beta,t)
        for u in (-1,0,1):
            def value(a):
                return sum(x*u**i for i,x in enumerate(a))
            x,y = value(p),value(q)
            if x<=0 or abs(y/x-1)>Q(3,8):
                raise ArithmeticError((beta,k,u))
        p = q
    a = (1+3*t)**N
    if not (6*N*t/(1+3*N*t) <= 2*(1-1/a) <= 6*N*t):
        raise ArithmeticError("chord")
    if beta and not (1-Q(1,4*beta) <= 1/a and N*t <= Q(1,3*(4*beta-1))):
        raise ArithmeticError("cap")
    print("beta",beta,"incident faces",faces,"factors",steps*N,"checked")

if __name__ == "__main__":
    for beta in (0,1,8,9,16,32):
        check(beta,6,1)
        check(beta,1,4)
