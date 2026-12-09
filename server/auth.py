import hmac

from fastapi import HTTPException, Request, Security
from fastapi.security.api_key import APIKeyHeader

from .settings import settings

api_key_header = APIKeyHeader(name="Authorization", auto_error=False)


async def require_key(
    request: Request, auth: str | None = Security(api_key_header)
) -> str | None:
    expected = getattr(request.app.state, "api_key", settings.api_key)
    if expected is None:
        return None

    if not auth:
        raise HTTPException(401, "Missing API key")

    token = auth.removeprefix("Bearer ").strip()
    if not hmac.compare_digest(token.encode("utf-8"), str(expected).encode("utf-8")):
        raise HTTPException(status_code=401, detail="Invalid API key")
    return token
