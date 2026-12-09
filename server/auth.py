import hmac
import os

from fastapi import HTTPException, Request, Security
from fastapi.security.api_key import APIKeyHeader

from .settings import settings

api_key_header = APIKeyHeader(name="Authorization", auto_error=False)
admin_key_header = APIKeyHeader(name="X-RL-Admin-Key", auto_error=False)


def _check_token(provided: str | None, expected: str, label: str) -> str:
    if not provided:
        raise HTTPException(401, f"Missing {label}")
    token = provided.removeprefix("Bearer ").strip()
    if not hmac.compare_digest(token.encode("utf-8"), expected.encode("utf-8")):
        raise HTTPException(status_code=401, detail=f"Invalid {label}")
    return token


async def require_key(
    request: Request, auth: str | None = Security(api_key_header)
) -> str | None:
    expected = getattr(request.app.state, "api_key", settings.api_key)
    if expected is None:
        return None
    return _check_token(auth, str(expected), "API key")


async def require_rl_admin_key(
    request: Request,
    auth: str | None = Security(api_key_header),
    admin_hdr: str | None = Security(admin_key_header),
) -> str | None:
    admin_expected = getattr(
        request.app.state, "rl_admin_key", os.environ.get("LEAN_RL_ADMIN_KEY")
    )
    if admin_expected:
        return _check_token(admin_hdr or auth, str(admin_expected), "RL admin key")
    return await require_key(request, auth)
